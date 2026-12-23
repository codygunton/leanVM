module

public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Leaf
public import ProverAsm.Bus.X64.Sort.QsK.SsIns
public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Ss
public import ProverAsm.Bus.X64.Sort.QsK.SsUU.Ins
public import ProverAsm.Bus.X64.Sort.SmallP.Mid

/-!
# `quicksort<(usize, usize)>`'s small sort: the inlined `sort4_stable`s

What the picks (`SsUU.Picks`) evaluate to: over a region at element `o` of `cur`, `sort4_stable`'s choices
`s4 (ltI keyUU cur) o` (`ev_picks`), and the fifth comparison (`ev_c5`).
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsUU

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs ProverAsm.Bus.X64.Sort.QsK.Ss
open ProverAsm.Bus.X64.Sort.SmallP (hl srcL srcR Ins ltI s4 s4_lt regions_of)
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)
open ProverX64V3Clmul.Std.UsizeUsizeLt6

set_option Elab.async false

@[expose] public section

/-! ## The picks' values -/

/-- A pair's words are words. -/
abbrev Wd (x : T) : Prop := x.1 < 2 ^ 64 ∧ x.2 < 2 ^ 64

/-- The code's compare's byte is the key's order. -/
theorem lessF_lt [Kraken.Labels] {E : Env} {a0 a1 b0 b1 : Sym} {x y : T} (hx : Wd x) (hy : Wd y)
    (ha0 : a0.eval E = BitVec.ofNat 64 x.1) (ha1 : a1.eval E = BitVec.ofNat 64 x.2)
    (hb0 : b0.eval E = BitVec.ofNat 64 y.1) (hb1 : b1.eval E = BitVec.ofNat 64 y.2) :
    (InsUU.lessF a0 a1 b0 b1).eval E =
      if SmallP.ltB keyUU x y then BitVec.ofNat 64 1 else BitVec.ofNat 64 0 := by
  rw [InsUU.lessF_eval hx hy ha0 ha1 hb0 hb1]
  unfold SmallP.ltB
  by_cases h : keyUU x < keyUU y
  · rw [ite_eq_right (fun h' => absurd ((lexLe_key hy.2 hx.2).mp h') (by omega)), decide_eq_true h]; rfl
  · rw [ite_eq_left ((lexLe_key hy.2 hx.2).mpr (by omega)), decide_eq_false h]; rfl

/-- The code's compare, tested: the key's order. -/
theorem tz_lt [Kraken.Labels] {E : Env} {a0 a1 b0 b1 : Sym} {x y : T} (hx : Wd x) (hy : Wd y)
    (ha0 : a0.eval E = BitVec.ofNat 64 x.1) (ha1 : a1.eval E = BitVec.ofNat 64 x.2)
    (hb0 : b0.eval E = BitVec.ofNat 64 y.1) (hb1 : b1.eval E = BitVec.ofNat 64 y.2) :
    (tz (InsUU.lessF a0 a1 b0 b1)).eval E = !SmallP.ltB keyUU x y := by
  have := InsUU.condK hx hy ha0 ha1 hb0 hb1
  simp only [SBool.eval] at this
  rw [show (tz (InsUU.lessF a0 a1 b0 b1)).eval E = !!(tz (InsUU.lessF a0 a1 b0 b1)).eval E from
    (Bool.not_not _).symm]
  change (!(SBool.not (tz _)).eval E) = _
  unfold tz
  rw [InsUU.condK hx hy ha0 ha1 hb0 hb1, Bool.not_not]
  unfold SmallP.ltB
  by_cases h : keyUU x < keyUU y
  · rw [decide_eq_true h, decide_eq_false (fun h' => absurd ((lexLe_key hy.2 hx.2).mp h') (by omega))]; rfl
  · rw [decide_eq_false h, decide_eq_true ((lexLe_key hy.2 hx.2).mpr (by omega))]; rfl

theorem ev_ite [Kraken.Labels] {E : Env} (c : SBool) (x y : Sym) :
    (Sym.ite c x y).eval E = if c.eval E then x.eval E else y.eval E := rfl

/-- `16` times a byte `0` or `1`. -/
theorem ev_z4 [Kraken.Labels] {E : Env} {c : Sym} {p : Bool}
    (hc : c.eval E = if p then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) :
    (z4 c).eval E = if p then BitVec.ofNat 64 16 else BitVec.ofNat 64 0 := by
  show BinOp.apply .shl .W32 (UnOp.apply (.zext .W8) .W32 (c.eval E)) (BitVec.ofNat 64 4) = _
  rw [hc]; cases p <;> decide

theorem ev_iBz [Kraken.Labels] {E : Env} {c : Sym} {p : Bool}
    (hc : c.eval E = if p then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) :
    (z4 (.bin .merge .W8 (zx8 c) (.bin .xor .W8 (zx8 c) (.lit 1)))).eval E =
      if p then BitVec.ofNat 64 0 else BitVec.ofNat 64 16 := by
  show BinOp.apply .shl .W32 (UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8
    (UnOp.apply (.zext .W8) .W32 (c.eval E)) (BinOp.apply .xor .W8 (UnOp.apply (.zext .W8) .W32 (c.eval E))
      (BitVec.ofNat 64 1)))) (BitVec.ofNat 64 4) = _
  rw [hc]; cases p <;> decide

theorem ev_iDz [Kraken.Labels] {E : Env} {c : Sym} {p : Bool}
    (hc : c.eval E = if p then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) :
    (Sym.bin .shl .W32 (.bin .xor .W32 (zx8 c) (.lit 3)) (.lit 4)).eval E =
      if p then BitVec.ofNat 64 32 else BitVec.ofNat 64 48 := by
  show BinOp.apply .shl .W32 (BinOp.apply .xor .W32 (UnOp.apply (.zext .W8) .W32 (c.eval E))
    (BitVec.ofNat 64 3)) (BitVec.ofNat 64 4) = _
  rw [hc]; cases p <;> decide

/-- The indices of `a`, `b`, `c`, `d`. -/
abbrev nA (cur : List T) (o : Nat) : Nat := if ltI keyUU cur (o + 1) o then o + 1 else o
abbrev nB (cur : List T) (o : Nat) : Nat := if ltI keyUU cur (o + 1) o then o else o + 1
abbrev nC (cur : List T) (o : Nat) : Nat := if ltI keyUU cur (o + 3) (o + 2) then o + 3 else o + 2
abbrev nD (cur : List T) (o : Nat) : Nat := if ltI keyUU cur (o + 3) (o + 2) then o + 2 else o + 3

/-- `s4`'s picks by the indices of `a` to `d`. -/
theorem s4_1 (cur : List T) (o : Nat) : (s4 (ltI keyUU cur) o).1 =
    if ltI keyUU cur (nC cur o) (nA cur o) then nC cur o else nA cur o := by
  simp only [s4, nA, nC]

theorem s4_2 (cur : List T) (o : Nat) : (s4 (ltI keyUU cur) o).2.1 =
    if ltI keyUU cur (nC cur o) (nA cur o) then nA cur o else
      if ltI keyUU cur (nD cur o) (nB cur o) then nC cur o else nB cur o := by
  simp only [s4, nA, nB, nC, nD]

theorem s4_3 (cur : List T) (o : Nat) : (s4 (ltI keyUU cur) o).2.2.1 =
    if ltI keyUU cur (nD cur o) (nB cur o) then nD cur o else
      if ltI keyUU cur (nC cur o) (nA cur o) then nB cur o else nC cur o := by
  simp only [s4, nA, nB, nC, nD]

theorem s4_4 (cur : List T) (o : Nat) : (s4 (ltI keyUU cur) o).2.2.2 =
    if ltI keyUU cur (nD cur o) (nB cur o) then nB cur o else nD cur o := by
  simp only [s4, nB, nD]

theorem ite_notB {α : Type} (c : Bool) (a b : α) : (if (!c) = true then a else b) = if c = true then b else a := by
  cases c <;> rfl

theorem nA_le {cur : List T} {o : Nat} : o ≤ nA cur o ∧ nA cur o < o + 4 := by unfold nA; split <;> omega
theorem nB_le {cur : List T} {o : Nat} : o ≤ nB cur o ∧ nB cur o < o + 4 := by unfold nB; split <;> omega
theorem nC_le {cur : List T} {o : Nat} : o + 2 ≤ nC cur o ∧ nC cur o < o + 4 := by unfold nC; split <;> omega
theorem nD_le {cur : List T} {o : Nat} : o ≤ nD cur o ∧ nD cur o < o + 4 := by unfold nD; split <;> omega

/-- `16 (k - o)` past element `o`. -/
theorem el_off (v : BitVec 64) {o k : Nat} (h : o ≤ k) : el v o + BitVec.ofNat 64 (16 * (k - o)) = el v k := by
  rw [addr_add]; congr 2; omega

/-- The compare of the pairs at two regions' bases. -/
theorem ev_c5 [Kraken.Labels] {E : Env} {ur ul n n' : Nat} {a b : BitVec 64} {x y : T}
    (hur : E.regions[ur]? = some (a, n)) (hul : E.regions[ul]? = some (b, n')) (hx : PairAt E.mem0 a x)
    (hy : PairAt E.mem0 b y) : (c5 ur ul).eval E = SmallP.ltB keyUU x y := by
  have z : ∀ c : BitVec 64, c + BitVec.ofNat 64 0 = c := fun c => BitVec.add_zero c
  obtain ⟨x0, x1⟩ := pair_load hur (o := 0) (by rw [z]; exact hx)
  obtain ⟨y0, y1⟩ := pair_load hul (o := 0) (by rw [z]; exact hy)
  show (!(tz (InsUU.lessF (.load ur 0 8) (.load ur 8 8) (.load ul 0 8) (.load ul 8 8))).eval E) = _
  rw [tz_lt (a0 := .load ur 0 8) (a1 := .load ur 8 8) (b0 := .load ul 0 8) (b1 := .load ul 8 8) (pair_lt hx)
    (pair_lt hy) x0 x1 y0 y1, Bool.not_not]

theorem toNat16 {k : Nat} (hk : k < 4) : (BitVec.ofNat 64 (16 * k)).toNat = 16 * k := by
  rw [BitVec.toNat_ofNat]; omega

section
variable [Kraken.Labels] {E : Env} {cur : List T} {v : BitVec 64} {r o nr : Nat}
  (hb : E.regions[r]? = some (el v o, nr)) (hv : ElemsAt PairAt 16 E.mem0 v cur) (ho : o + 4 ≤ cur.length)
include hb hv ho

/-- `is_less` on `cur`'s indices. -/
local notation "lt" => ltI keyUU cur

omit [Kraken.Labels] in
/-- Element `o + j`, its words. -/
theorem wd {j : Nat} (hj : j < 4) : E.load r (16 * j) 8 = BitVec.ofNat 64 (cur.getD (o + j) default).1 ∧
    E.load r (16 * j + 8) 8 = BitVec.ofNat 64 (cur.getD (o + j) default).2 := by
  refine pair_load hb ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, addr_add, ← Nat.mul_add]
  exact hv (o + j) (by omega)

omit [Kraken.Labels] hb in
theorem wd_lt {i : Nat} (hi : i < o + 4) : Wd (cur.getD i default) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact pair_lt (hv i (by omega))

/-- The element at an index `i` of the group, from an index sum. -/
theorem wdx {i : Nat} (hi : o ≤ i) (hi4 : i < o + 4) {c : Nat} {ix : Sym}
    (hix : (ix.eval E).toNat + c = 16 * (i - o)) :
    (kx r c ix 0).eval E = BitVec.ofNat 64 (cur.getD i default).1 ∧
      (kx r c ix 1).eval E = BitVec.ofNat 64 (cur.getD i default).2 := by
  obtain ⟨w0, w1⟩ := wd hb hv ho (j := i - o) (by omega)
  rw [show o + (i - o) = i by omega] at w0 w1
  refine ⟨?_, ?_⟩
  · show E.load r (c + 8 * 0 + (ix.eval E).toNat) 8 = _
    rw [show c + 8 * 0 + (ix.eval E).toNat = 16 * (i - o) by omega]; exact w0
  · show E.load r (c + 8 * 1 + (ix.eval E).toNat) 8 = _
    rw [show c + 8 * 1 + (ix.eval E).toNat = 16 * (i - o) + 8 by omega]; exact w1

theorem ev_cB {j1 j2 : Nat} (h1 : j1 < 4) (h2 : j2 < 4) :
    (cB r (16 * j1) (16 * j2)).eval E = if lt (o + j1) (o + j2) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0 :=
  lessF_lt (wd_lt hv ho (by omega)) (wd_lt hv ho (by omega)) (wd hb hv ho h1).1 (wd hb hv ho h1).2 (wd hb hv ho h2).1
    (wd hb hv ho h2).2

theorem ev_c1 : (c1 r).eval E = if lt (o + 1) o then BitVec.ofNat 64 1 else BitVec.ofNat 64 0 := by
  have := ev_cB hb hv ho (j1 := 1) (j2 := 0) (by omega) (by omega)
  rwa [Nat.add_zero] at this

theorem ev_c2 : (c2 r).eval E = if lt (o + 3) (o + 2) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0 :=
  ev_cB hb hv ho (j1 := 3) (j2 := 2) (by omega) (by omega)

theorem ev_iA : (iA r).eval E = BitVec.ofNat 64 (16 * (nA cur o - o)) := by
  rw [iA, ev_z4 (ev_c1 hb hv ho)]; unfold nA; split <;> simp

theorem ev_iB : (iB r).eval E = BitVec.ofNat 64 (16 * (nB cur o - o)) := by
  rw [iB, ev_iBz (ev_c1 hb hv ho)]; unfold nB; split <;> simp

theorem ev_iC : (iC r).eval E = BitVec.ofNat 64 (16 * (nC cur o - o - 2)) := by
  rw [iC, ev_z4 (ev_c2 hb hv ho)]; unfold nC; split <;> simp

theorem ev_iD : (iD r).eval E = BitVec.ofNat 64 (16 * (nD cur o - o)) := by
  rw [iD, ev_iDz (ev_c2 hb hv ho)]; unfold nD; split <;> simp

theorem ev_c3 : (c3 r).eval E = lt (nC cur o) (nA cur o) := by
  obtain ⟨a1, a2⟩ := nA_le (cur := cur) (o := o)
  obtain ⟨c1', c2'⟩ := nC_le (cur := cur) (o := o)
  have kc := wdx hb hv ho (i := nC cur o) (c := 32) (ix := iC r) (by omega) (by omega)
    (by rw [ev_iC hb hv ho, toNat16 (by omega)]; omega)
  have ka := wdx hb hv ho (i := nA cur o) (c := 0) (ix := iA r) (by omega) (by omega)
    (by rw [ev_iA hb hv ho, toNat16 (by omega)]; omega)
  show (!(tz (InsUU.lessF (kx r 32 (iC r) 0) (kx r 32 (iC r) 1) (kx r 0 (iA r) 0) (kx r 0 (iA r) 1))).eval E) = _
  rw [tz_lt (wd_lt hv ho c2') (wd_lt hv ho a2) kc.1 kc.2 ka.1 ka.2, Bool.not_not]
  rfl

theorem ev_c4n : (c4n r).eval E = !lt (nD cur o) (nB cur o) := by
  obtain ⟨b1, b2⟩ := nB_le (cur := cur) (o := o)
  obtain ⟨d1, d2⟩ := nD_le (cur := cur) (o := o)
  have kd := wdx hb hv ho (i := nD cur o) (c := 0) (ix := iD r) (by omega) (by omega)
    (by rw [ev_iD hb hv ho, toNat16 (by omega)]; omega)
  have kb := wdx hb hv ho (i := nB cur o) (c := 0) (ix := iB r) (by omega) (by omega)
    (by rw [ev_iB hb hv ho, toNat16 (by omega)]; omega)
  show (tz (InsUU.lessF (kx r 0 (iD r) 0) (kx r 0 (iD r) 1) (kx r 0 (iB r) 0) (kx r 0 (iB r) 1))).eval E = _
  rw [tz_lt (wd_lt hv ho d2) (wd_lt hv ho b2) kd.1 kd.2 kb.1 kb.2]
  rfl

theorem ev_c4 : (c4 r).eval E = lt (nD cur o) (nB cur o) := by
  show (!(c4n r).eval E) = _
  rw [ev_c4n hb hv ho, Bool.not_not]

/-- **The picks** are `s4`'s, from the addresses of `a` to `d`. -/
theorem ev_picks {pa pb pc pd : Sym} (ha : pa.eval E = el v (nA cur o)) (hb' : pb.eval E = el v (nB cur o))
    (hc : pc.eval E = el v (nC cur o)) (hd : pd.eval E = el v (nD cur o)) :
    (minU r pa pc).eval E = el v (s4 lt o).1 ∧ (ulU r pa pb pc).eval E = el v (s4 lt o).2.1 ∧
      (urU r pb pc pd).eval E = el v (s4 lt o).2.2.1 ∧ (maxU r pb pd).eval E = el v (s4 lt o).2.2.2 := by
  have e3 := ev_c3 hb hv ho
  have e4 := ev_c4 hb hv ho
  have e4n := ev_c4n hb hv ho
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [minU, ev_ite, e3, ha, hc, s4_1]
    exact (apply_ite (el v) _ _ _).symm
  · rw [ulU, ev_ite, ev_ite, e3, e4, ha, hb', hc, s4_2, ← apply_ite (el v), ← apply_ite (el v)]
  · rw [urU, ev_ite, ev_ite, e3, e4, hb', hc, hd, s4_3, ← apply_ite (el v), ← apply_ite (el v)]
  · rw [maxU, ev_ite, e4n, hb', hd, s4_4, ite_notB]
    exact (apply_ite (el v) _ _ _).symm

end


/-! ## Into `s8`: the groups' regions -/

section
variable [Kraken.Labels] {m0 : MachineData} {pre cur : List T} {E : Env}

/-- The scratch's word `j`, at RSP plus a literal. -/
theorem ev_spW {j : Nat} (hj : j < 8) (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56)) :
    (Sym.ptr 0 (-776 + 8 * (j : Int))).eval E = sp m0 + BitVec.ofInt 64 (8 * (j : Int)) := by
  rw [ev_ptr h0, ← sp_eq, BitVec.add_assoc]
  congr 1
  interval_cases j <;> decide

/-- **`s8`'s aliases**, from its regions: `v[0, 4)`, `v[h, h + 4)`, the scratch's `[0, 4)` and `[h, h + 4)`. -/
theorem al_s8 {h : Nat} (hh : h < 2 ^ 28) (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56))
    (h1 : E.base 1 = vC m0 pre) (h2 : E.base 2 = el (vC m0 pre) h) (h3 : E.base 3 = sp m0)
    (h4 : E.base 4 = el (sp m0) h) (h20 : E.vars 20 = vC m0 pre) (h31 : E.vars 31 = BitVec.ofNat 64 h) :
    ∀ q ∈ s8.aliases, q.1.eval E = E.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  have v31 : (Sym.var 31).eval E = BitVec.ofNat 64 h := h31
  simp only [s8, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with ((rfl | rfl) | hq) | rfl
  · rw [ev_var, h1, h20, ofInt0]
  · rw [ev_add, ev_var, ev_sh4 v31 (by omega), h2, h20, ofInt0]
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
    dsimp only
    rw [ev_spW (List.mem_range.mp hj) h0, h3]
  · rw [spAdd, ev_add, rspS, ev_ptr h0, ev_sh4 v31 (by omega), h4, ← rsp_eq]
    exact add16 _ _

end

/-- The ghosts of `s8`'s regions (`gB4`): `v + 16 h`, the scratch, its `[h]`. -/
theorem ev_gB4 [Kraken.Labels] {m0 : MachineData} {pre : List T} {E : Env} {h : Nat} (hh : h < 2 ^ 28)
    (h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56)) (h20 : E.vars 20 = vC m0 pre)
    (h31 : E.vars 31 = BitVec.ofNat 64 h) :
    vHs.eval E = el (vC m0 pre) h ∧ (Sym.ptr 0 (-776)).eval E = sp m0 ∧
      (Sym.bin .add .W64 (.bin .add .W64 rspS (sh4 (.var 31))) (.lit 16)).eval E = el (sp m0) h := by
  have v31 : (Sym.var 31).eval E = BitVec.ofNat 64 h := h31
  refine ⟨?_, by rw [ev_ptr h0, sp_eq], ?_⟩
  · rw [vHs, ev_add, ev_var, ev_sh4 v31 (by omega), h20]
  · rw [ev_add, ev_add, rspS, ev_ptr h0, ev_sh4 v31 (by omega), ev_lit, BitVec.add_assoc,
      BitVec.add_comm (BitVec.ofNat 64 (16 * h)), ← BitVec.add_assoc, rsp_eq]

/-- The regions of a cut from `s8`'s: `v[0, 4)`, `v[h, h + 4)` and the picks in `cur` (read only), the scratch's
`[0, 4)` and `[h, h + 4)`. -/
def Cls [Kraken.Labels] (xs : List T) (m0 : MachineData) (pre cur : List T) (B : Cut2) (g : Nat → BitVec 64) : Prop :=
  ∀ r b n, 1 ≤ r → (B.regions g)[r]? = some (b, n) →
    (r ∈ B.ro ∧ 0 < n ∧ InCur xs m0 pre b n) ∨ (r = 3 ∧ b = sp m0 ∧ n = 64) ∨
      (r = 4 ∧ b = el (sp m0) (hl cur) ∧ n = 64)

section
variable [Host] {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData} {pre cur : List T}

/-- `n` bytes of `cur` from element `j`. -/
theorem inCur (hpre : Pre LexLe rt S L σ xs m0) (hp : (pre ++ cur).Perm xs) {j n : Nat}
    (hj : 16 * j + n ≤ 16 * cur.length) : InCur xs m0 pre (el (vC m0 pre) j) n := by
  have hl : pre.length + cur.length = xs.length := by simpa using hp.length_eq
  have := el_v_nat (cur := cur) hpre hp (i := j) (by omega)
  unfold InCur
  simp only [vC, SsF.vC] at this ⊢
  omega

/-- **The regions of a cut from `s8`'s are apart**, past those both read only. -/
theorem hap_cls (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S) {B : Cut2} {g : Nat → BitVec 64}
    (hc : Cls xs m0 pre cur B g) (h4 : 4 ≤ hl cur) (h44 : hl cur ≤ 44) :
    ∀ r r2 b n b2 n2, 1 ≤ r → 1 ≤ r2 → r ≠ r2 → (B.regions g)[r]? = some (b, n) →
      (B.regions g)[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2 := by
  intro r r2 b n b2 n2 hr hr2 hne hb hb2 hro
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have e3 := el_sp_nat hpre hS (j := 0) (by omega)
  have e4 := el_sp_nat hpre hS (j := hl cur) (by omega)
  rw [el_zero] at e3
  rcases hc r b n hr hb with ⟨h1, -, c1⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
    rcases hc r2 b2 n2 hr2 hb2 with ⟨h2, -, c2⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact absurd (hro.elim (· h1) (· h2)) id
  all_goals first
    | exact absurd rfl hne
    | (unfold Apart; omega)
    | (unfold Apart; unfold InCur at *; omega)

end

/-! ## The stores -/

/-- Element `i` of a run, by `getD`. -/
theorem pair_get {d : DataMem} {a : BitVec 64} {M : List T} (hv : ElemsAt PairAt 16 d a M) {i : Nat}
    (hi : i < M.length) : PairAt d (el a i) (M.getD i default) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact hv i hi

/-- **A pair stored as the fifth comparison chooses**: the pair at region `x`'s base if `c`, else at `y`'s. -/
theorem put_sel [Kraken.Labels] {E : Env} {Sy : SState} {d : MachineData} (hm : Match E Sy d) {r o n : Nat}
    {b : BitVec 64} (hr : E.regions[r]? = some (b, n)) {c : SBool} {x y : Nat}
    (hc : SmallP.cpB Sy r o 16 (selW c x y) = true) (hon : o + 16 ≤ n) {X Y : T} {bx b' : BitVec 64} {nx ny : Nat}
    (hx : E.regions[x]? = some (bx, nx)) (hy : E.regions[y]? = some (b', ny)) (hX : PairAt E.mem0 bx X)
    (hY : PairAt E.mem0 b' Y) : PairAt d.dmem (b + BitVec.ofNat 64 o) (if c.eval E then X else Y) := by
  refine SmallP.put_elem pairAt_moves pairAt_mapped hm hr (src := selW c x y) hc hon (r' := if c.eval E then x else y)
    (o' := 0)
    (fun w _ => by show (if c.eval E then _ else _) = _; split <;> rfl) ?_
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
  cases c.eval E
  · show PairAt E.mem0 (E.base y) Y; rw [Env.base_eq hy]; exact hY
  · show PairAt E.mem0 (E.base x) X; rw [Env.base_eq hx]; exact hX

/-! ## Into `s8` -/

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState}

/-- **From `8` elements, into `s8`**: from the frame's top at `357`, `v[0, 4)`, `v[h, h + 4)`, the scratch's `[0, 4)`
and `[h, h + 4)` born. -/
theorem to_s8 (hpre : Pre LexLe rt S L σ xs m0) (hS : uu.F ≤ S) {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : AtQ 16 F' k S σ xs m0 top357 P g st) {σc : RtState} {pre cur : List T}
    (hlen : pre.length + cur.length = xs.length) (h8 : 8 ≤ cur.length) (h16 : cur.length < 16)
    (e20 : g 20 = vC m0 pre) (e21 : g 21 = BitVec.ofNat 64 cur.length) (e31 : g 31 = BitVec.ofNat 64 (hl cur))
    (hB : Base rt S σ xs m0 σc pre cur st.data) (hv : EAt st.data (vC m0 pre) cur) :
    AtQ 16 F' k S σ xs m0 s8 (fun g d => ∃ σc pre cur, PS4 rt S σ xs m0 σc pre cur g d)
      (gOf (σOf s8 top357.S) (top357.envAt k g st.data)) st := by
  have hF : uu.F = 848 := rfl
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hh : hl cur = cur.length / 2 := rfl
  set E := top357.envAt k g st.data with hE
  set g' := gOf (σOf s8 top357.S) E with hg'
  have b17 : g 17 = rspOf m0 - BitVec.ofNat 64 F' := base_fr hA
  have h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F', F' + 8) := by
    show some (g 17, F' + 8) = _; rw [b17]
  have gk := fun j x (hj : (j, x) ∈ idG [20, 21, 31] ++ gB4) => gOf_of gTS4 hj E
  have g20 : g' 20 = vC m0 pre := (gk 20 (.var 20) (by decide)).trans e20
  have g21 : g' 21 = BitVec.ofNat 64 cur.length := (gk 21 (.var 21) (by decide)).trans e21
  have g31 : g' 31 = BitVec.ofNat 64 (hl cur) := (gk 31 (.var 31) (by decide)).trans e31
  have v31 : (Sym.var 31).eval E = BitVec.ofNat 64 (hl cur) := e31
  have g25 : g' 25 = el (vC m0 pre) (hl cur) := by
    refine (gk 25 vHs (by decide)).trans ?_
    rw [vHs, ev_add, ev_var, ev_sh4 v31 (by omega)]
    exact congrArg (· + _) e20
  have g26 : g' 26 = sp m0 := (gk 26 (.ptr 0 (-776)) (by decide)).trans (by rw [ev_ptr h0, sp_eq])
  have g27 : g' 27 = el (sp m0) (hl cur) := by
    refine (gk 27 _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))).trans ?_
    rw [ev_add, ev_add, rspS, ev_ptr h0, ev_sh4 v31 (by omega), ev_lit, BitVec.add_assoc,
      BitVec.add_comm (BitVec.ofNat 64 (16 * hl cur)), ← BitVec.add_assoc, rsp_eq]
  have g17 : g' 17 = g 17 := by
    show (sv _ 17).eval _ = _; rw [sv_low2 okTS4 (by decide)]; rfl
  have hp : (pre ++ cur).Perm xs := hB.2.2.2.1
  have e3 := el_sp_nat hpre (show 848 ≤ S by omega) (j := 0) (by omega)
  have e4 := el_sp_nat hpre (show 848 ≤ S by omega) (j := hl cur) (by omega)
  rw [el_zero] at e3
  have hR : s8.regions g' = [(g' 17, F' + 8), (g' 20, 64), (g' 25, 64), (g' 26, 64), (g' 27, 64)] := rfl
  have hcls : Cls xs m0 pre cur s8 g' := by
    intro r b n hr hb
    rw [hR] at hb
    rcases get5 hr hb with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
      simp only [Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
    · refine .inl ⟨by decide, by decide, ?_⟩
      rw [g20, ← el_zero (vC m0 pre)]; exact inCur hpre hp (by omega)
    · exact .inl ⟨by decide, by decide, by rw [g25]; exact inCur hpre hp (by omega)⟩
    · exact .inr (.inl ⟨rfl, g26, rfl⟩)
    · exact .inr (.inr ⟨rfl, g27, rfl⟩)
  refine to_cutS (B := s8) hpre (show F' ≤ S from le_trans (by decide) hS) hA rfl
    (fun q hq => List.mem_singleton.mp hq) hA.m hA.pc okTS4 (fun q hq => by cases hq) rfl rfl
    g17 ?_ (hap_cls hpre (by omega) hcls (by omega) (by omega)) ?_ ?_ ?_
  · intro r hr b n hb
    rcases hcls r b n hr hb with ⟨-, hn, c⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · have := regions_lt (B := s8.toCut) hb
      have hr5 : r < 5 := this
      exact (regOk_of_sl hpre (c.sl hpre) hn (by simp [s8]; omega)).s
    · exact regOk_of_stk hpre (InScr.stk (D := 840) hpre (by omega) (by unfold InScr; omega)) (by decide) (by decide)
    · exact regOk_of_stk hpre (InScr.stk (D := 840) hpre (by omega) (by unfold InScr; omega)) (by decide) (by decide)
  · set E2 := s8.envAt k g' st.data with hE2
    have h02 : E2.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
      show some (g' 17, F' + 8) = _; rw [g17]; exact h0
    exact al_s8 (h := hl cur) (by omega) h02 (Env.base_eq (show E2.regions[1]? = _ from rfl) |>.trans g20)
      (Env.base_eq (show E2.regions[2]? = _ from rfl) |>.trans g25)
      (Env.base_eq (show E2.regions[3]? = _ from rfl) |>.trans g26)
      (Env.base_eq (show E2.regions[4]? = _ from rfl) |>.trans g27) g20 g31
  · intro q hq
    simp only [s8, top357, top, shrinkC, frOnly, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    refine SmallP.align3 (show (s8.envAt k g' st.data).regions[3]? = some (g' 26, 64) from rfl) ?_
    rw [g26, sp, rsp_sub (show 824 ≤ (rspOf m0).toNat from le_trans (le_trans (by decide) hS) hS0)]
    have := pre_align hpre.1.1
    omega
  · exact ⟨σc, pre, cur, hB, ⟨g20, g21, by omega⟩, h8, h16, hv, g31, g25, g26, g27⟩

end

/-! ## The cuts in the `sort4_stable`s -/

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- `Parts` of a cut from `s8`'s. -/
theorem parts_cls {pre cur : List T} {B : Cut2} {g : Nat → BitVec 64} (hpre : Pre LexLe rt S L σ xs m0)
    (hS : 848 ≤ S) (hc : Cls xs m0 pre cur B g) (h44 : hl cur ≤ 44) : Parts 840 xs m0 pre B g := by
  intro r hr b n hb
  obtain ⟨hS0, -⟩ := nums hpre
  have e3 := el_sp_nat hpre hS (j := 0) (by omega)
  have e4 := el_sp_nat hpre hS (j := hl cur) (by omega)
  rw [el_zero] at e3
  rcases hc r b n hr hb with ⟨-, hn, c⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact ⟨hn, .inl c⟩
  · exact ⟨by decide, .inr (by unfold InScr; omega)⟩
  · exact ⟨by decide, .inr (by unfold InScr; omega)⟩

/-- **The regions of `s8` and of a cut with picks past them** classify: from their ghosts. -/
theorem cls_q {pre cur : List T} {B : Cut2} {l : List Nat} {g : Nat → BitVec 64} (hpre : Pre LexLe rt S L σ xs m0)
    (hp : (pre ++ cur).Perm xs) (hrs : B.rs = s8.rs ++ pickR l)
    (hro : B.ro = [1, 2] ++ (List.range l.length).map (· + 5)) (h8 : 8 ≤ cur.length)
    (g20 : g 20 = vC m0 pre) (g25 : g 25 = el (vC m0 pre) (hl cur)) (g26 : g 26 = sp m0)
    (g27 : g 27 = el (sp m0) (hl cur)) (hl' : ∀ j ∈ l, ∃ i, i < cur.length ∧ g j = el (vC m0 pre) i) :
    Cls xs m0 pre cur B g := by
  have hh : hl cur = cur.length / 2 := rfl
  intro r b n hr hb
  obtain ⟨p, hpr, rfl, rfl⟩ := regions_of hb
  rw [hrs] at hpr
  by_cases h5 : r < 5
  · rw [List.getElem?_append_left (by simp [s8]; omega)] at hpr
    have ro1 : 1 ∈ B.ro := by rw [hro]; simp
    have ro2 : 2 ∈ B.ro := by rw [hro]; simp
    interval_cases r <;> simp only [s8, top357, top, shrinkC, List.getElem?_cons_succ, List.getElem?_cons_zero,
      Option.some.injEq] at hpr <;> subst hpr <;> dsimp only
    · exact .inl ⟨ro1, by decide, by rw [g20, ← el_zero (vC m0 pre)]; exact inCur hpre hp (by omega)⟩
    · exact .inl ⟨ro2, by decide, by rw [g25]; exact inCur hpre hp (by omega)⟩
    · exact .inr (.inl ⟨rfl, g26, rfl⟩)
    · exact .inr (.inr ⟨rfl, g27, rfl⟩)
  · have hl5 : (s8.rs).length = 5 := rfl
    rw [List.getElem?_append_right (by omega), hl5, pickR, List.getElem?_map] at hpr
    cases hj : l[r - 5]? with
    | none => rw [hj] at hpr; cases hpr
    | some j =>
      rw [hj, Option.map_some, Option.some.injEq] at hpr
      subst hpr
      have hlt : r - 5 < l.length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hj; cases hj
      obtain ⟨i, hi, hgi⟩ := hl' j (List.mem_of_getElem? hj)
      refine .inl ⟨by rw [hro]; exact List.mem_append_right _ (List.mem_map.mpr ⟨r - 5, List.mem_range.mpr hlt, by omega⟩),
        show 0 < 16 by decide, ?_⟩
      dsimp only
      rw [hgi]; exact inCur hpre hp (by omega)

/-- **A leaf into a cut with picks**: its regions from its ghosts (`cls_q`), `s8`'s aliases and the picks'. -/
theorem into_q (hpre : Pre LexLe rt S L σ xs m0) (hS : uu.F ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {pre cur : List T}
    (hA : AtQ 16 F' k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some (17, 56)) (hAd : A.dirty = [(0, 0, 48)])
    (hAp : Parts 840 xs m0 pre A g) {B : Cut2} {l : List Nat} (hrs : B.rs = s8.rs ++ pickR l)
    (hro : B.ro = [1, 2] ++ (List.range l.length).map (· + 5)) (hal : B.aliases = s8.aliases ++ pickA l)
    (hbd : B.bounds = [alignFact 3 16]) (hborn : ∀ r, 1 ≤ r → r < B.rs.length → r ∈ B.born)
    (hBd : B.dirty = [(0, 0, 48)]) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + B.i)) (hok : edgeOk2 (σOf B Sy) A B 1 Sy (limOf A) = true)
    (hp : (pre ++ cur).Perm xs) (h8 : 8 ≤ cur.length) (h16 : cur.length < 16)
    (g20 : gOf (σOf B Sy) (A.envAt k g st.data) 20 = vC m0 pre)
    (g31 : gOf (σOf B Sy) (A.envAt k g st.data) 31 = BitVec.ofNat 64 (hl cur))
    (g25 : gOf (σOf B Sy) (A.envAt k g st.data) 25 = el (vC m0 pre) (hl cur))
    (g26 : gOf (σOf B Sy) (A.envAt k g st.data) 26 = sp m0)
    (g27 : gOf (σOf B Sy) (A.envAt k g st.data) 27 = el (sp m0) (hl cur))
    (hl' : ∀ j ∈ l, ∃ i, i < cur.length ∧ gOf (σOf B Sy) (A.envAt k g st.data) j = el (vC m0 pre) i)
    {P' : (Nat → BitVec 64) → MachineData → Prop} (hP : P' (gOf (σOf B Sy) (A.envAt k g st.data)) st'.data) :
    AtQ 16 F' k S σ xs m0 B P' (gOf (σOf B Sy) (A.envAt k g st.data)) st' := by
  set g' := gOf (σOf B Sy) (A.envAt k g st.data) with hg'
  have hF : uu.F = 848 := rfl
  have hh : hl cur = cur.length / 2 := rfl
  obtain ⟨hS0, -⟩ := nums hpre
  have hc := cls_q hpre hp hrs hro h8 g20 g25 g26 g27 hl'
  have hB0 : B.rs[0]? = some (17, F' + 8) := by rw [hrs]; rfl
  refine to_cutS hpre (show F' ≤ S from le_trans (by decide) hS) hA hA0
    (fun q hq => by rw [hAd] at hq; exact List.mem_singleton.mp hq) hm hpc hok
    (limOk_of_parts hpre (by omega) hA0 hAp) hB0 hBd (e17_of hok) ?_ (hap_cls hpre (by omega) hc (by omega) (by omega))
    ?_ ?_ hP
  · intro r hr b n hb
    have hlt : r < B.rs.length := regions_lt (B := B.toCut) hb
    rcases hc r b n hr hb with ⟨-, hn, c⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact (regOk_of_sl hpre (c.sl hpre) hn (hborn r hr hlt)).s
    · exact regOk_of_stk hpre (InScr.stk (D := 840) hpre (by omega) (by
        have := el_sp_nat hpre (show 848 ≤ S by omega) (j := 0) (by omega); rw [el_zero] at this
        unfold InScr; omega)) (by decide) (hborn 3 hr hlt)
    · exact regOk_of_stk hpre (InScr.stk (D := 840) hpre (by omega) (by
        have := el_sp_nat hpre (show 848 ≤ S by omega) (j := hl cur) (by omega)
        unfold InScr; omega)) (by decide) (hborn 4 hr hlt)
  · set E2 := B.envAt k g' st'.data with hE2
    have rr : ∀ r (p : Nat × Nat), B.rs[r]? = some p → E2.regions[r]? = some (g' p.1, p.2) := fun r p h => by
      rw [reg_at, h]; rfl
    have b : ∀ r (p : Nat × Nat), B.rs[r]? = some p → E2.base r = g' p.1 := fun r p h => Env.base_eq (rr r p h)
    have h02 : E2.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
      rw [rr 0 _ hB0]
      show some (g' 17, 56) = _
      rw [hg', e17_of hok, base_fr hA]
    rw [hal]
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · exact al_s8 (h := hl cur) (by omega) h02 ((b 1 (20, 64) (by rw [hrs]; rfl)).trans g20)
        ((b 2 (25, 64) (by rw [hrs]; rfl)).trans g25) ((b 3 (26, 64) (by rw [hrs]; rfl)).trans g26)
        ((b 4 (27, 64) (by rw [hrs]; rfl)).trans g27) g20 g31 q hq
    · obtain ⟨⟨j, i⟩, hji, rfl⟩ := List.mem_map.mp hq
      have hj : l[i]? = some j := by simpa using List.mem_zipIdx_iff_getElem?.mp hji
      have hr : B.rs[i + 5]? = some (j, 16) := by
        rw [hrs, List.getElem?_append_right (by simp [s8]), show i + 5 - s8.rs.length = i from rfl, pickR,
          List.getElem?_map, hj]; rfl
      show (Sym.var j).eval E2 = E2.base (i + 5) + BitVec.ofInt 64 0
      rw [ofInt0, b _ _ hr]; rfl
  · intro q hq
    rw [hbd, List.mem_singleton] at hq
    subst hq
    refine SmallP.align3 (show (B.envAt k g' st'.data).regions[3]? = some (g' 26, 64) by rw [reg_at, hrs]; rfl) ?_
    rw [g26, sp, rsp_sub (show 824 ≤ (rspOf m0).toNat by omega)]
    have := pre_align hpre.1.1
    omega

/-- **The first `sort4_stable`'s comparisons**: from `s8` to `q1`, its picks the ghosts `22`, `23`, `24`, `28`. -/
theorem s8_step (hp : Placed code k) (hpre : Pre LexLe rt S L σ xs m0) (hS : uu.F ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtQ 16 F' k S σ xs m0 s8 (fun g d => ∃ σc pre cur, PS4 rt S σ xs m0 σc pre cur g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtQ 16 F' k S σ xs m0 q1
      (fun g d => ∃ σc pre cur, PQ1 rt S σ xs m0 σc pre cur g d) g' st') st := by
  obtain ⟨σc, pre, cur, hB, ⟨e20, e21, h33⟩, h8, h16, hv, e31, e25, e26, e27⟩ := hA.p
  have hF : uu.F = 848 := rfl
  have hh : hl cur = cur.length / 2 := rfl
  have hp' : (pre ++ cur).Perm xs := hB.2.2.2.1
  have hc := cls_q (l := []) (B := s8) hpre hp' rfl rfl h8 e20 e25 e26 e27 (fun j hj => by cases hj)
  have hpA := parts_cls hpre (by omega) hc (by omega)
  set E := s8.envAt k g st.data with hE
  have h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    show some (g 17, 56) = _; rw [base_fr hA]
  refine At2.walk hp hA (cuts := cutsS) (jt := uuJt) wS4 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hB', -⟩ := base_leaf hpre (by omega) hA rfl rfl hpA hm (ww_of_edgeOk2 okS4Q1) hB
  have keep : ∀ {a : BitVec 64} {M : List T}, EAt st.data a M → EAt st'.data a M := fun h =>
    ElemsAt.of_eq pairAt_local h fun t _ => hm.sameOutside_within hA.wf wS4w _ fun ⟨q, hq, _⟩ => by cases hq
  have r1 : E.regions[1]? = some (el (vC m0 pre) 0, 64) := by
    rw [el_zero]; show some (g 20, 64) = _; rw [e20]
  have v20 : (Sym.var 20).eval E = vC m0 pre := e20
  have ho : 0 + 4 ≤ cur.length := by omega
  have ad : ∀ {kk : Nat} {ix : Sym}, ix.eval E = BitVec.ofNat 64 (16 * (kk - 0)) →
      (Sym.bin .add .W64 (.var 20) ix).eval E = el (vC m0 pre) kk := fun h => by rw [ev_add, v20, h, Nat.sub_zero]
  have adC : pC1.eval E = el (vC m0 pre) (nC cur 0) := by
    have := nC_le (cur := cur) (o := 0)
    rw [pC1, addL, ev_add, ev_lit, ad (kk := nC cur 0 - 2) (by rw [ev_iC r1 hv ho, Nat.sub_zero, Nat.sub_zero]), addr_add]
    congr 2; omega
  obtain ⟨p1, p2, p3, p4⟩ := ev_picks r1 hv ho (ad (ev_iA r1 hv ho)) (ad (ev_iB r1 hv ho)) adC (ad (ev_iD r1 hv ho))
  obtain ⟨l1, l2, l3, l4⟩ := s4_lt (ltI keyUU cur) 0
  obtain ⟨b25, b26, b27⟩ := ev_gB4 (E := E) (h := hl cur) (by omega) h0 e20 e31
  have gk := fun j x (hj : (j, x) ∈ idG [20, 21, 31] ++ gB4 ++ [(22, minU 1 pA1 pC1), (23, ulU 1 pA1 pB1 pC1),
      (24, urU 1 pB1 pC1 pD1), (28, maxU 1 pB1 pD1)]) => gOf_of gS4Q1 hj E
  have g20 := (gk 20 (.var 20) (by decide)).trans e20
  have g21 := (gk 21 (.var 21) (by decide)).trans e21
  have g31 := (gk 31 (.var 31) (by decide)).trans e31
  have g25 := (gk 25 vHs (by decide)).trans b25
  have g26 := (gk 26 (.ptr 0 (-776)) (by decide)).trans b26
  have g27 := (gk 27 _ (by decide)).trans b27
  have g22 := (gk 22 _ (by decide)).trans p1
  have g23 := (gk 23 _ (by decide)).trans p2
  have g24 := (gk 24 _ (by decide)).trans p3
  have g28 := (gk 28 _ (by decide)).trans p4
  refine .done _ ⟨_, into_q hpre hS hA rfl rfl hpA (B := q1) (l := [22, 23, 24, 28]) rfl rfl rfl rfl
    (fun r h1 h2 => by have : q1.rs.length = 9 := rfl; simp only [q1, List.mem_cons]; omega) rfl hm hpc okS4Q1 hp' h8 h16
    g20 g31 g25 g26 g27 ?_ ⟨σc, pre, cur, ⟨hB', ⟨g20, g21, h33⟩, h8, h16, keep hv, g31, g25, g26, g27⟩,
      g22, g23, g24, g28⟩⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact ⟨_, by omega, g22⟩
  · exact ⟨_, by omega, g23⟩
  · exact ⟨_, by omega, g24⟩
  · exact ⟨_, by omega, g28⟩

/-- **The first `sort4_stable`'s stores, the second's comparisons**: from `q1` to `q2`, the first group's three below
its maximum in the scratch, the second group's picks the ghosts `22`, `23`, `24`, `29`. -/
theorem q1_step (hp : Placed code k) (hpre : Pre LexLe rt S L σ xs m0) (hS : uu.F ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtQ 16 F' k S σ xs m0 q1 (fun g d => ∃ σc pre cur, PQ1 rt S σ xs m0 σc pre cur g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', AtQ 16 F' k S σ xs m0 q2
      (fun g d => ∃ σc pre cur, PQ2 rt S σ xs m0 σc pre cur g d) g' st') st := by
  obtain ⟨σc, pre, cur, ⟨hB, ⟨e20, e21, h33⟩, h8, h16, hv, e31, e25, e26, e27⟩, e22, e23, e24, e28⟩ := hA.p
  have hF : uu.F = 848 := rfl
  have hh : hl cur = cur.length / 2 := rfl
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hp' : (pre ++ cur).Perm xs := hB.2.2.2.1
  obtain ⟨l1, l2, l3, l4⟩ := s4_lt (ltI keyUU cur) 0
  have hc := cls_q (l := [22, 23, 24, 28]) (B := q1) hpre hp' rfl rfl h8 e20 e25 e26 e27 (by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact ⟨_, by omega, e22⟩
    · exact ⟨_, by omega, e23⟩
    · exact ⟨_, by omega, e24⟩
    · exact ⟨_, by omega, e28⟩)
  have hpA := parts_cls hpre (by omega) hc (by omega)
  set E := q1.envAt k g st.data with hE
  have h0 : E.regions[0]? = some (rspOf m0 - BitVec.ofNat 64 48, 56) := by
    show some (g 17, 56) = _; rw [base_fr hA]
  refine At2.walk hp hA (cuts := cutsS) (jt := uuJt) wQ1 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  obtain ⟨hB', -⟩ := base_leaf hpre (by omega) hA rfl rfl hpA hm (ww_of_edgeOk2 okQ1Q2) hB
  have hso := hm.sameOutside_within hA.wf wQ1w
  have r3 : E.regions[3]? = some (sp m0, 64) := by show some (g 26, 64) = _; rw [e26]
  have e3 := el_sp_nat hpre (show 848 ≤ S by omega) (j := 0) (by omega)
  rw [el_zero] at e3
  have hv0 := el_v_nat (cur := cur) hpre hp' (i := 0) (by omega)
  rw [el_zero] at hv0
  have hlen : pre.length + cur.length = xs.length := by simpa using hp'.length_eq
  have hv' : EAt st'.data (vC m0 pre) cur := keep_run hso hv (by simp only [vC, SsF.vC] at hv0 ⊢; omega)
    fun q hq b n hb => by
      rw [List.mem_singleton] at hq; subst hq
      rw [r3, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb
      simp only [vC, SsF.vC] at hv0 ⊢; omega
  -- the first group's three below its maximum
  have pr := fun i (hi : i < cur.length) => pair_get hv hi
  have rg : ∀ r j i, q1.rs[r]? = some (j, 16) → g j = el (vC m0 pre) i → E.regions[r]? = some (el (vC m0 pre) i, 16) :=
    fun r j i h hg => by rw [reg_at, h]; show some (g j, 16) = _; rw [hg]
  have r5 := rg 5 22 _ rfl e22
  have r6 := rg 6 23 _ rfl e23
  have r7 := rg 7 24 _ rfl e24
  obtain ⟨c0, c1, c2⟩ := cQ1
  have hc5 : (c5 7 6).eval E = ltI keyUU cur (s4 (ltI keyUU cur) 0).2.2.1 (s4 (ltI keyUU cur) 0).2.1 :=
    ev_c5 r7 r6 (pr _ (by omega)) (pr _ (by omega))
  have x0 : PairAt E.mem0 (el (vC m0 pre) (s4 (ltI keyUU cur) 0).1 + BitVec.ofNat 64 0)
      (cur.getD (s4 (ltI keyUU cur) 0).1 default) := by
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact pr _ (by omega)
  have s0 := put_pair hm r3 c0 (by omega) r5 x0
  have s1 := put_sel hm r3 c1 (by omega) r7 r6 (pr _ (by omega)) (pr _ (by omega))
  have s2 := put_sel hm r3 c2 (by omega) r6 r7 (pr _ (by omega)) (pr _ (by omega))
  rw [hc5, ← apply_ite (cur.getD · default)] at s1 s2
  have hsc : EAt st'.data (sp m0) ((SmallP.grp keyUU cur 0).take 3) := by
    rw [SmallP.grp_s4]
    intro i hi
    simp only [List.take, List.length_cons, List.length_nil] at hi
    match i, hi with
    | 0, _ => exact s0
    | 1, _ => exact s1
    | 2, _ => exact s2
  -- the second group's picks
  have hh4 : hl cur + 4 ≤ cur.length := by omega
  have r2 : E.regions[2]? = some (el (vC m0 pre) (hl cur), 64) := by
    show some (g 25, 64) = _; rw [e25]
  obtain ⟨b25, b26, b27⟩ := ev_gB4 (E := E) (h := hl cur) (by omega) h0 e20 e31
  have ad : ∀ {kk : Nat} {ix : Sym}, ix.eval E = BitVec.ofNat 64 (16 * (kk - hl cur)) → hl cur ≤ kk →
      (Sym.bin .add .W64 vHs ix).eval E = el (vC m0 pre) kk := fun h hk => by rw [ev_add, b25, h, el_off _ hk]
  obtain ⟨a1, -⟩ := nA_le (cur := cur) (o := hl cur)
  obtain ⟨bb1, -⟩ := nB_le (cur := cur) (o := hl cur)
  obtain ⟨cc1, -⟩ := nC_le (cur := cur) (o := hl cur)
  obtain ⟨d1, -⟩ := nD_le (cur := cur) (o := hl cur)
  have adC : pC2.eval E = el (vC m0 pre) (nC cur (hl cur)) := by
    have h32 : BitVec.ofNat 64 (16 * (nC cur (hl cur) - hl cur - 2)) + BitVec.ofNat 64 32 =
        BitVec.ofNat 64 (16 * (nC cur (hl cur) - hl cur)) := by
      rw [← BitVec.ofNat_add]; congr 1; omega
    rw [pC2, addL, ev_add, ev_lit, ev_add, BitVec.add_comm ((iC 2).eval E), b25, ev_iC r2 hv hh4, BitVec.add_assoc, h32,
      el_off _ (by omega)]
  have adD : pD2.eval E = el (vC m0 pre) (nD cur (hl cur)) := by
    rw [pD2, ev_add, BitVec.add_comm, b25, ev_iD r2 hv hh4, el_off _ d1]
  obtain ⟨p1, p2, p3, p4⟩ := ev_picks r2 hv hh4 (ad (ev_iA r2 hv hh4) a1) (ad (ev_iB r2 hv hh4) bb1) adC adD
  obtain ⟨m1, m2, m3, m4⟩ := s4_lt (ltI keyUU cur) (hl cur)
  have gk := fun j x (hj : (j, x) ∈ idG [20, 21, 28, 31] ++ gB4 ++ [(22, minU 2 pA2 pC2), (23, ulU 2 pA2 pB2 pC2),
      (24, urU 2 pB2 pC2 pD2), (29, maxU 2 pB2 pD2)]) => gOf_of gQ1Q2 hj E
  have g20 := (gk 20 (.var 20) (by decide)).trans e20
  have g21 := (gk 21 (.var 21) (by decide)).trans e21
  have g28 := (gk 28 (.var 28) (by decide)).trans e28
  have g31 := (gk 31 (.var 31) (by decide)).trans e31
  have g25 := (gk 25 vHs (by decide)).trans b25
  have g26 := (gk 26 (.ptr 0 (-776)) (by decide)).trans b26
  have g27 := (gk 27 _ (by decide)).trans b27
  have g22 := (gk 22 _ (by decide)).trans p1
  have g23 := (gk 23 _ (by decide)).trans p2
  have g24 := (gk 24 _ (by decide)).trans p3
  have g29 := (gk 29 _ (by decide)).trans p4
  refine .done _ ⟨_, into_q hpre hS hA rfl rfl hpA (B := q2) (l := [28, 22, 23, 24, 29]) rfl rfl rfl rfl
    (fun r h1 h2 => by have : q2.rs.length = 10 := rfl; simp only [q2, List.mem_cons]; omega) rfl hm hpc okQ1Q2 hp' h8
    h16 g20 g31 g25 g26 g27 ?_ ⟨σc, pre, cur, ⟨⟨hB', ⟨g20, g21, h33⟩, h8, h16, hv', g31, g25, g26, g27⟩, hsc, g28,
      g22, g23, g24, g29⟩⟩⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, by omega, g28⟩
  · exact ⟨_, by omega, g22⟩
  · exact ⟨_, by omega, g23⟩
  · exact ⟨_, by omega, g24⟩
  · exact ⟨_, by omega, g29⟩

/-- **Into the left half's insertion.** -/
theorem into_lp {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} {pre : List T} (hpre : Pre LexLe rt S L σ xs m0) (hS : 848 ≤ S)
    (hA : AtQ 16 F' k S σ xs m0 A P g st) (hA0 : A.rs[0]? = some fr48) (hAd : A.dirty = [(0, 0, F')])
    (hAp : Parts 840 xs m0 pre A g) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : st'.pc = Host.addrOf (k + lp.i)) (hok : edgeOk2 (σOf lp Sy) A lp 1 Sy (limOf A) = true) {σc : RtState}
    {cur : List T} (hP : PLp rt S σ xs m0 σc pre cur (gOf (σOf lp Sy) (A.envAt k g st.data)) st'.data) :
    AtQ 16 F' k S σ xs m0 (node 1) (fact rt S σ xs m0 1) (gOf (σOf lp Sy) (A.envAt k g st.data)) st' :=
  to_topc hpre hS hA hA0 hAd hAp hm hpc hok rfl rfl (fun r h1 h2 => by have : (node 1).rs.length = 1 := rfl; omega)
    rfl (parts_zero rfl _) (hap_zero rfl _) (fun q hq => by cases hq) ⟨σc, pre, cur, hP⟩

/-- **The second `sort4_stable`'s stores**: both halves' first four sorted in the scratch, then the left half's
insertion from `4`, or (`h = 4`) the left half sorted, the right half's. -/
theorem q2_step (hp : Placed code k) (hpre : Pre LexLe rt S L σ xs m0) (hS : uu.F ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtQ 16 F' k S σ xs m0 q2 (fun g d => ∃ σc pre cur, PQ2 rt S σ xs m0 σc pre cur g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ j g', AtQ 16 F' k S σ xs m0 (node j) (fact rt S σ xs m0 j) g' st')
      st := by
  obtain ⟨σc, pre, cur, ⟨hB, ⟨e20, e21, h33⟩, h8, h16, hv, e31, e25, e26, e27⟩, hsc3, e28, e22, e23, e24, e29⟩ := hA.p
  have hF : uu.F = 848 := rfl
  have hh : hl cur = cur.length / 2 := rfl
  obtain ⟨hS0, hS1, hend, hsl⟩ := nums hpre
  have hp' : (pre ++ cur).Perm xs := hB.2.2.2.1
  have hlen : pre.length + cur.length = xs.length := by simpa using hp'.length_eq
  obtain ⟨l1, l2, l3, l4⟩ := s4_lt (ltI keyUU cur) 0
  obtain ⟨m1, m2, m3, m4⟩ := s4_lt (ltI keyUU cur) (hl cur)
  have hc := cls_q (l := [28, 22, 23, 24, 29]) (B := q2) hpre hp' rfl rfl h8 e20 e25 e26 e27 (by
    intro j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl
    · exact ⟨_, by omega, e28⟩
    · exact ⟨_, by omega, e22⟩
    · exact ⟨_, by omega, e23⟩
    · exact ⟨_, by omega, e24⟩
    · exact ⟨_, by omega, e29⟩)
  have hpA := parts_cls hpre (by omega) hc (by omega)
  set E := q2.envAt k g st.data with hE
  have v21 : (Sym.var 21).eval E = BitVec.ofNat 64 cur.length := e21
  have v31 : (Sym.var 31).eval E = BitVec.ofNat 64 (hl cur) := e31
  have r3 : E.regions[3]? = some (sp m0, 64) := by show some (g 26, 64) = _; rw [e26]
  have r4 : E.regions[4]? = some (el (sp m0) (hl cur), 64) := by show some (g 27, 64) = _; rw [e27]
  have e3 := el_sp_nat hpre (show 848 ≤ S by omega) (j := 0) (by omega)
  have e4 := el_sp_nat hpre (show 848 ≤ S by omega) (j := hl cur) (by omega)
  rw [el_zero] at e3
  have hv0 := el_v_nat (cur := cur) hpre hp' (i := 0) (by omega)
  rw [el_zero] at hv0
  have pr := fun i (hi : i < cur.length) => pair_get hv hi
  have rg : ∀ r j i, q2.rs[r]? = some (j, 16) → g j = el (vC m0 pre) i → E.regions[r]? = some (el (vC m0 pre) i, 16) :=
    fun r j i h hg => by rw [reg_at, h]; show some (g j, 16) = _; rw [hg]
  have r5 := rg 5 28 _ rfl e28
  have r6 := rg 6 22 _ rfl e22
  have r7 := rg 7 23 _ rfl e23
  have r8 := rg 8 24 _ rfl e24
  have r9 := rg 9 29 _ rfl e29
  have z : ∀ x : BitVec 64, x + BitVec.ofNat 64 0 = x := fun x => BitVec.add_zero x
  -- the presorted halves
  have hL : Ins keyUU (srcL cur) (SmallP.grp keyUU cur 0 ++ (srcL cur).drop 4) 4 :=
    SmallP.ins_grp (by simp only [srcL, List.length_take]; omega) fun j hj => SmallP.srcL_get (by
      simp only [srcL, List.length_take]; omega)
  have hR : Ins keyUU (srcR cur) (SmallP.grp keyUU cur (hl cur) ++ (srcR cur).drop 4) 4 :=
    SmallP.ins_grp (by simp only [srcR, List.length_drop]; omega) fun j _ => SmallP.srcR_get
  have tL := List.take_left' (SmallP.grp_length keyUU cur 0) (l₂ := (srcL cur).drop 4)
  have tR := List.take_left' (SmallP.grp_length keyUU cur (hl cur)) (l₂ := (srcR cur).drop 4)
  -- the leaf's memory
  have leaf : ∀ {st' : MachineState}, Match E wQ2.S0 st'.data →
      Base rt S σ xs m0 σc pre cur st'.data ∧ EAt st'.data (vC m0 pre) cur ∧
        EAt st'.data (sp m0) (SmallP.grp keyUU cur 0) ∧ EAt st'.data (el (sp m0) (hl cur)) (SmallP.grp keyUU cur (hl cur)) := by
    intro st' hm
    obtain ⟨hB', -⟩ := base_leaf hpre (by omega) hA rfl rfl hpA hm (ww_of_edgeOk2 okQ2Lp) hB
    have hso := hm.sameOutside_within hA.wf wQ2w.1
    have hd : ∀ (a : BitVec 64) (M : List T),
        ((sp m0).toNat + 64 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ (sp m0).toNat + 48) →
        ((el (sp m0) (hl cur)).toNat + 64 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ (el (sp m0) (hl cur)).toNat) →
        ∀ q ∈ [(3, 48, 64), (4, 0, 64)], ∀ b n, E.regions[q.1]? = some (b, n) →
          b.toNat + q.2.2 ≤ a.toNat ∨ a.toNat + 16 * M.length ≤ b.toNat + q.2.1 := by
      intro a M h1 h2 q hq b n hb
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · rw [r3, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; dsimp only; omega
      · rw [r4, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; dsimp only; omega
    have hv' := keep_run hso hv (by simp only [vC, SsF.vC] at hv0 ⊢; omega) (hd _ _ (by
      simp only [vC, SsF.vC] at hv0 ⊢; omega) (by simp only [vC, SsF.vC] at hv0 ⊢; omega))
    have h3 := keep_run hso hsc3 (by simp only [List.length_take, SmallP.grp_length]; omega)
      (hd _ _ (by simp only [List.length_take, SmallP.grp_length]; omega) (by
        simp only [List.length_take, SmallP.grp_length]; omega))
    obtain ⟨c3, c4, c5', c6, c7⟩ := cQ2 _ (List.mem_cons_self ..)
    have hc5 : (c5 8 7).eval E = ltI keyUU cur (s4 (ltI keyUU cur) (hl cur)).2.2.1 (s4 (ltI keyUU cur) (hl cur)).2.1 :=
      ev_c5 r8 r7 (pr _ (by omega)) (pr _ (by omega))
    have x3 := put_pair hm r3 c3 (by omega) r5 (by rw [z]; exact pr _ (by omega))
    have y0 := put_pair hm r4 c4 (by omega) r6 (by rw [z]; exact pr _ (by omega))
    have y1 := put_sel hm r4 c5' (by omega) r8 r7 (pr _ (by omega)) (pr _ (by omega))
    have y2 := put_sel hm r4 c6 (by omega) r7 r8 (pr _ (by omega)) (pr _ (by omega))
    have y3 := put_pair hm r4 c7 (by omega) r9 (by rw [z]; exact pr _ (by omega))
    rw [hc5, ← apply_ite (cur.getD · default)] at y1 y2
    refine ⟨hB', hv', ?_, ?_⟩
    · rw [SmallP.grp_s4] at h3 ⊢
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      match i, hi with
      | 0, _ => exact h3 0 (by simp)
      | 1, _ => exact h3 1 (by simp)
      | 2, _ => exact h3 2 (by simp)
      | 3, _ => exact x3
    · rw [SmallP.grp_s4]
      intro i hi
      simp only [List.length_cons, List.length_nil] at hi
      match i, hi with
      | 0, _ => exact y0
      | 1, _ => exact y1
      | 2, _ => exact y2
      | 3, _ => exact y3
  have hσ : ∀ σ', gsOk σ' (idG [20, 21, 31] ++ [(30, .lit 4), (32, .bin .sub .W64 (.var 21) (.var 31))]) = true →
      gOf σ' E 20 = vC m0 pre ∧ gOf σ' E 21 = BitVec.ofNat 64 cur.length ∧ gOf σ' E 31 = BitVec.ofNat 64 (hl cur) ∧
        gOf σ' E 30 = BitVec.ofNat 64 4 ∧ gOf σ' E 32 = BitVec.ofNat 64 (cur.length - hl cur) := by
    intro σ' h
    refine ⟨(gOf_of h (j := 20) (x := .var 20) (by decide) E).trans e20,
      (gOf_of h (j := 21) (x := .var 21) (by decide) E).trans e21, (gOf_of h (j := 31) (x := .var 31) (by decide) E).trans e31,
      gOf_of h (j := 30) (x := .lit 4) (by decide) E, (gOf_of h (j := 32) (x := .bin .sub .W64 (.var 21) (.var 31)) (by decide) E).trans ?_⟩
    rw [SmallP.ev_sub, v21, v31, sub_eq_iff_eq_add, ← BitVec.ofNat_add, Nat.sub_add_cancel (by omega)]
  refine At2.walk hp hA (cuts := cutsS) (jt := uuJt) wQ2 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `4 < h`: the left half's insertion from `4`
    have h4 : 4 < hl cur := by
      have : (SBool.cmp .ult .W64 (.lit 4) (.var 31)).eval E = true := hc.1
      rw [SmallP.c_lt4 v31 (by omega)] at this
      exact of_decide_eq_true this
    obtain ⟨hB', hv', hL4, hR4⟩ := leaf hm
    obtain ⟨g20, g21, g31, g30, g32⟩ := hσ _ gQ2.1
    refine .done _ ⟨1, _, into_lp hpre (by omega) hA rfl rfl hpA hm hpc okQ2Lp ⟨hB', ⟨g20, g21, h33⟩, by omega, hv',
      4, _, _, ⟨by omega, by omega, hL, hR, by rw [tL]; exact hL4, by rw [tR]; exact hR4, g30, g31, g32⟩, h4⟩⟩
  · -- `h = 4`: the left half sorted, the right half's insertion
    have h4 : hl cur = 4 := by
      have : (SBool.cmp .ult .W64 (.lit 4) (.var 31)).eval E = false := hc.1
      rw [SmallP.c_lt4 v31 (by omega)] at this
      have := of_decide_eq_false this
      omega
    obtain ⟨hB', hv', hL4, hR4⟩ := leaf hm
    obtain ⟨g20, g21, g31, g30, g32⟩ := hσ _ gQ2.2
    have hsl : (srcL cur).length = 4 := by simp only [srcL, List.length_take]; omega
    obtain ⟨hperm, hsort⟩ := SmallP.ins_done (key := keyUU) (L := SmallP.grp keyUU cur 0) (by
      rw [hsl]
      have := hL
      rwa [List.drop_of_length_le (by omega), List.append_nil] at this)
    exact .done _ ⟨5, _, into_rp hpre (by omega) hA rfl rfl hpA hm hpc okQ2Rp ⟨hB', ⟨g20, g21, h33⟩, by omega, hv',
      4, _, _, ⟨by omega, by omega, hR, by rw [tR]; exact hR4, g30, g31, g32⟩, hperm, hsort, hL4⟩⟩

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsUU
