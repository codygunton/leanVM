module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Row12
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Ctl12
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Pair12

/-!
# `Closure12`: into the code of a pair of rows

The steps `s = 1024 t + 2 p` and `s + 1` are within every vector, so the code reads their inputs: `pair_addr` the addresses, `enter` the walk to the
code, `names` its inputs' ghosts.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C12

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure12 (code)
open ProverAsm.Commit.X64.RunLayers (At2.learnAll)

public section

/-- **The addresses of the elements and of the rows of a pair**, as `pairσ` and the code compute them. -/
theorem pair_addr [Kraken.Labels] {E : Env} {A : OpenAddrs} {R : BitVec 64} {t p s : Nat} (hs : s = 1024 * t + 2 * p) (hsl : s < 2 ^ 64)
    (h53 : (Sym.var 53).eval E = A.claim) (h45 : (Sym.var 45).eval E = A.packP) (h47 : (Sym.var 47).eval E = A.eqP)
    (h49 : (Sym.var 49).eval E = A.inP) (h51 : (Sym.var 51).eval E = A.sumsP) (h54 : (Sym.var 54).eval E = R + BitVec.ofNat 64 (96 * (1024 * t)))
    (h58 : (Sym.var 58).eval E = BitVec.ofNat 64 (24576 * t + 40)) (h59 : (Sym.var 59).eval E = BitVec.ofNat 64 (49152 * t + 88))
    (h60 : (Sym.var 60).eval E = BitVec.ofNat 64 (1024 * t)) (h65 : (Sym.var 65).eval E = BitVec.ofNat 64 (2 * p))
    (h66 : (Sym.var 66).eval E = BitVec.ofNat 64 (48 * p)) :
    tS.eval E = BitVec.ofNat 64 s ∧ (Sym.bin .shr .W64 tS (.lit 4)).eval E = BitVec.ofNat 64 (s / 16) ∧
    (ad (.var 53) (ml (x3 (.bin .and .W32 (.var 65) (.lit 14))) 8)).eval E = A.claim + BitVec.ofNat 64 (24 * (s % 16)) ∧
    (ad (ad (.var 53) (.lit 72)) (ml (x3 (.bin .and .W32 (ad tS (.lit 1)) (.lit 15))) 8)).eval E = A.claim + BitVec.ofNat 64 (72 + 24 * ((s + 1) % 16)) ∧
    (ad (.var 45) (ml (x3 (.bin .shr .W64 tS (.lit 4))) 8)).eval E = A.packP + BitVec.ofNat 64 (24 * (s / 16)) ∧
    (ad (.var 66) (ad (.var 47) (.var 58))).eval E = A.eqP + BitVec.ofNat 64 (24 * s + 40) ∧
    (ad (.var 66) (ad (.var 49) (.var 58))).eval E = A.inP + BitVec.ofNat 64 (24 * s + 40) ∧
    (ad (ad (.var 59) (.var 51)) (ml (.var 66) 2)).eval E = A.sumsP + BitVec.ofNat 64 (48 * s + 88) ∧
    (ad (.var 54) (ml (.var 66) 4)).eval E = R + BitVec.ofNat 64 (96 * s) := by
  have htS : tS.eval E = BitVec.ofNat 64 s := (nv_add h60 h65).trans (num_eq hs.symm)
  have hq : (Sym.bin .shr .W64 tS (.lit 4)).eval E = BitVec.ofNat 64 (s / 16) := nv_shr htS (by omega) (by decide)
  have x3e : ∀ {a : Sym} {y : Nat}, a.eval E = BitVec.ofNat 64 y → (ml (x3 a) 8).eval E = BitVec.ofNat 64 (24 * y) := fun h ↦
    (nv_mul (nv_add h (nv_mul h 2)) 8).trans (num_eq (by omega))
  have hm : (Sym.bin .and .W32 (.var 65) (.lit 14)).eval E = BitVec.ofNat 64 (s % 16) :=
    (nv_and h65 (by decide) (by decide)).trans (num_eq (by rw [and14]; omega))
  have hm1 : (Sym.bin .and .W32 (ad tS (.lit 1)) (.lit 15)).eval E = BitVec.ofNat 64 ((s + 1) % 16) :=
    (nv_and (nv_add htS (nv_lit 1)) (by decide) (by decide)).trans (num_eq (and15 _))
  have cg : ∀ {B : BitVec 64} {y z : Nat}, y = z → B + BitVec.ofNat 64 y = B + BitVec.ofNat 64 z := fun h ↦ by rw [h]
  exact ⟨htS, hq, (pv_add (pv_zero h53) (x3e hm)).trans (cg (by omega)), (pv_add (pv_add (pv_zero h53) (nv_lit 72)) (x3e hm1)).trans (cg (by omega)),
    (pv_add (pv_zero h45) (x3e hq)).trans (cg (by omega)), (pv_add' h66 (pv_add (pv_zero h47) h58)).trans (cg (by omega)),
    (pv_add' h66 (pv_add (pv_zero h49) h58)).trans (cg (by omega)),
    (pv_add (pv_add' h59 (pv_zero h51)) (nv_mul h66 2)).trans (cg (by omega)), (pv_add h54 (nv_mul h66 4)).trans (cg (by omega))⟩

section
variable [Kraken.Labels] {x : Cx} {A : OpenAddrs} {I : OpenIn} {t p : Nat}

/-- The inputs' ghosts are not the pair's start's. -/
theorem P159.of_eq {g g' : Nat → BitVec 64} {d : MachineData} (hP : P159 x A I t p g d)
    (e : ∀ j, ¬ (100 ≤ j ∧ j < 133) → g' j = g j) : P159 x A I t p g' d where
  keep := hP.keep
  cs := hP.cs.keep fun q hq ↦ by
    have hk : (cstS x A I).map (·.1) ++ [80] = keysS := rfl
    have : q.1 ∈ keysS := by rw [← hk]; exact List.mem_append_left _ (List.mem_map_of_mem hq)
    have hb : ∀ j ∈ keysS, ¬ (100 ≤ j ∧ j < 133) := by decide
    exact e _ (hb _ this)
  tag := (e 80 (by decide)).symm ▸ hP.tag
  g62 := (e 62 (by decide)).trans hP.g62
  g57 := (e 57 (by decide)).trans hP.g57
  g56 := (e 56 (by decide)).trans hP.g56
  g58 := (e 58 (by decide)).trans hP.g58
  g59 := (e 59 (by decide)).trans hP.g59
  g60 := (e 60 (by decide)).trans hP.g60
  t1 := hP.t1
  t2 := hP.t2
  g54 := (e 54 (by decide)).trans hP.g54
  g61 := (e 61 (by decide)).trans hP.g61
  g64 := (e 64 (by decide)).trans hP.g64
  hp := hP.hp
  accR i hi := (e _ (by omega)).trans (hP.accR i hi)
  accS i hi := (e _ (by omega)).trans (hP.accS i hi)
  rows := hP.rows
  g63 := (e 63 (by decide)).trans hP.g63
  g65 := (e 65 (by decide)).trans hP.g65
  g66 := (e 66 (by decide)).trans hP.g66

/-- At the code's start: the pair, its objects and its rows' address. -/
structure Q188 (x : Cx) (A : OpenAddrs) (I : OpenIn) (t p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends P159 x A I t p g d where
  obj : ∀ q ∈ [(70, 24 * 2), (71, 24), (72, 24 * 2), (73, 24 * 2), (74, 48 * 2)], Obj x (g q.1) q.2
  g70 : g 70 = A.claim + BitVec.ofNat 64 (72 + 24 * ((1024 * t + 2 * p) % 16))
  g71 : g 71 = A.packP + BitVec.ofNat 64 (24 * ((1024 * t + 2 * p) / 16))
  g72 : g 72 = A.eqP + BitVec.ofNat 64 (24 * (1024 * t + 2 * p))
  g73 : g 73 = A.inP + BitVec.ofNat 64 (24 * (1024 * t + 2 * p))
  g74 : g 74 = A.sumsP + BitVec.ofNat 64 (48 * (1024 * t + 2 * p))
  g75 : g 75 = x.E.rowsP + BitVec.ofNat 64 (96 * (1024 * t + 2 * p))

theorem Q188.of_eq {g g' : Nat → BitVec 64} {d : MachineData} (hP : Q188 x A I t p g d)
    (e : ∀ j, ¬ (100 ≤ j ∧ j < 133) → g' j = g j) : Q188 x A I t p g' d :=
  { hP.toP159.of_eq e with
    obj := fun q hq ↦ by
      have hb : ∀ q ∈ [(70, 24 * 2), (71, 24), (72, 24 * 2), (73, 24 * 2), (74, 48 * 2)], ¬ (100 ≤ q.1 ∧ q.1 < 133) := by decide
      rw [e _ (hb q hq)]
      exact hP.obj q hq
    g70 := (e 70 (by decide)).trans hP.g70, g71 := (e 71 (by decide)).trans hP.g71, g72 := (e 72 (by decide)).trans hP.g72
    g73 := (e 73 (by decide)).trans hP.g73, g74 := (e 74 (by decide)).trans hP.g74, g75 := (e 75 (by decide)).trans hP.g75 }

theorem Q188.objs (h : Hyp x A I) {g : Nat → BitVec 64} {d : MachineData} (hQ : Q188 x A I t p g d) : Objs x A I 2 g := by
  have hn := h.nums hQ.t2
  have hpp := hQ.hp
  have hnr := h.inv.noWrap.2.2.2.2.2.2.2.2.1
  refine ⟨hQ.cs, hQ.tag, hQ.obj, fun i hi ↦ ⟨t, hQ.t1, hQ.t2, ?_⟩, ?_⟩
  · rw [hQ.g75]
    exact row_chunk hn.1 (m := 2) (by omega) (by omega) hn.2.2.2.2.1 hi
  · rw [hQ.g75]
    exact (noWrap_sub hnr (by omega) (by decide)).1

end

variable [Host] {x : Cx} {A : OpenAddrs} {I : OpenIn} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {t p : Nat}

/-- The regions' bases. -/
theorem pair_vals (h : Hyp x A I) {E : Env} {d : MachineData} (hP : P159 x A I t p E.vars d) {s : Nat} (hs : s = 1024 * t + 2 * p) :
    gOf pairσ E 70 = A.claim + BitVec.ofNat 64 (72 + 24 * (s % 16)) ∧ gOf pairσ E 71 = A.packP + BitVec.ofNat 64 (24 * (s / 16)) ∧
    gOf pairσ E 72 = A.eqP + BitVec.ofNat 64 (24 * s) ∧ gOf pairσ E 73 = A.inP + BitVec.ofNat 64 (24 * s) ∧
    gOf pairσ E 74 = A.sumsP + BitVec.ofNat 64 (48 * s) ∧ gOf pairσ E 75 = x.E.rowsP + BitVec.ofNat 64 (96 * s) := by
  have hn := h.nums hP.t2
  have hpp := hP.hp
  obtain ⟨c53, c45, c47, c49, c51, -, -, -, -⟩ := (Holds.vals hP.cs)
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8⟩ := pair_addr (E := E) (A := A) (R := x.E.rowsP) hs (by omega)
    c53 c45 c47 c49 c51 hP.g54 hP.g58 hP.g59 hP.g60 hP.g65 hP.g66
  have cg : ∀ {B : BitVec 64} {y z : Nat}, y = z → B + BitVec.ofNat 64 y = B + BitVec.ofNat 64 z := fun h ↦ by rw [h]
  have v70 : gOf pairσ E 70 = A.claim + BitVec.ofNat 64 (72 + 24 * (s % 16)) := (pv_add a2 (nv_lit 72)).trans (cg (by omega))
  have v71 : gOf pairσ E 71 = A.packP + BitVec.ofNat 64 (24 * (s / 16)) := a4
  have v72 : gOf pairσ E 72 = A.eqP + BitVec.ofNat 64 (24 * s) := (pv_neg a5 (c := 40) (by omega) (by decide)).trans (cg (by omega))
  have v73 : gOf pairσ E 73 = A.inP + BitVec.ofNat 64 (24 * s) := (pv_neg a6 (c := 40) (by omega) (by decide)).trans (cg (by omega))
  have v74 : gOf pairσ E 74 = A.sumsP + BitVec.ofNat 64 (48 * s) := (pv_neg a7 (c := 88) (by omega) (by decide)).trans (cg (by omega))
  have v75 : gOf pairσ E 75 = x.E.rowsP + BitVec.ofNat 64 (96 * s) := a8
  exact ⟨v70, v71, v72, v73, v74, v75⟩

/-- **The pair's objects.** -/
theorem Q188.mk' (h : Hyp x A I) {E : Env} {d d' : MachineData} (hP : P159 x A I t p E.vars d) (hK : Keep x d')
    (hr : RowsTo x d'.dmem (rowChunk * t + 2 * p)) : Q188 x A I t p (gOf pairσ E) d' := by
  have hn := h.nums hP.t2
  have hpp := hP.hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, l1, l2, l3, l4, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := h.src_inv
  obtain ⟨e1, e2⟩ := keepC_eq (x := x) (A := A) (I := I) (σ := pairσ) (by decide +kernel) (env := E)
  obtain ⟨v70, v71, v72, v73, v74, v75⟩ := pair_vals h hP rfl
  generalize hs : 1024 * t + 2 * p = s at v70 v71 v72 v73 v74 v75
  have hmu : A.claim + BitVec.ofNat 64 (72 + 24 * (s % 16)) = A.claim + 72#64 + BitVec.ofNat 64 (24 * (s % 16)) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  refine { hP with
    keep := hK, cs := hP.cs.keep e1, tag := e2 ▸ hP.tag, rows := hr, obj := fun q hq ↦ ?_
    accR := fun i hi ↦ by have := hP.accR i hi; interval_cases i <;> exact this
    accS := fun i hi ↦ by have := hP.accS i hi; interval_cases i <;> exact this
    g70 := hs ▸ v70, g71 := hs ▸ v71, g72 := hs ▸ v72, g73 := hs ▸ v73, g74 := hs ▸ v74, g75 := hs ▸ v75 }
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · rw [v70, hmu]
    exact obj_sub w2 (by omega) (by decide) fun q hq ↦ h.rd (.inr (.inl hq))
  · rw [v71]
    exact obj_sub w8 (by omega) (by decide) fun q hq ↦ h.rd (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))
  · rw [v72]
    exact obj_sub w9 (by omega) (by decide) fun q hq ↦ h.rd (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))))
  · rw [v73]
    exact obj_sub w10 (by omega) (by decide) fun q hq ↦ h.rd (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))))
  · rw [v74]
    exact obj_sub w11 (by omega) (by decide) fun q hq ↦ h.rd (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq))))))))))

/-- **The code's addresses are the regions'.** -/
theorem pair_alias (h : Hyp x A I) {E E' : Env} {d : MachineData} (hP : P159 x A I t p E.vars d)
    (hv : ∀ j < 90, ¬ (70 ≤ j ∧ j < 76) → E'.vars j = E.vars j) (hb : ∀ r, 16 ≤ r → r < 22 → E'.base r = gOf pairσ E (54 + r)) :
    ∀ q ∈ alP, q.1.eval E' = E'.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  have hn := h.nums hP.t2
  have hpp := hP.hp
  obtain ⟨c53, c45, c47, c49, c51, -, -, -, -⟩ := (Holds.vals hP.cs)
  obtain ⟨v70, v71, v72, v73, v74, v75⟩ := pair_vals h hP rfl
  generalize hs : 1024 * t + 2 * p = s at v70 v71 v72 v73 v74 v75
  have c : ∀ (j : Nat) {v : BitVec 64}, j < 90 ∧ ¬ (70 ≤ j ∧ j < 76) → E.vars j = v → (Sym.var j).eval E' = v := fun j v hj h ↦ (hv j hj.1 hj.2).trans h
  obtain ⟨-, -, a2, a3, a4, a5, a6, a7, a8⟩ := pair_addr (E := E') (A := A) (R := x.E.rowsP) hs.symm (by omega) (c 53 (by decide) c53)
    (c 45 (by decide) c45) (c 47 (by decide) c47) (c 49 (by decide) c49) (c 51 (by decide) c51) (c 54 (by decide) hP.g54) (c 58 (by decide) hP.g58)
    (c 59 (by decide) hP.g59) (c 60 (by decide) hP.g60) (c 65 (by decide) hP.g65) (c 66 (by decide) hP.g66)
  simp only [alP, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact alias_eq a2 ((hb _ (by decide) (by decide)).trans v70) (by push_cast; omega)
  · refine alias_eq a3 ((hb _ (by decide) (by decide)).trans v70) ?_
    have : (s + 1) % 16 = s % 16 + 1 := by omega
    push_cast [this]; omega
  · exact alias_eq a4 ((hb _ (by decide) (by decide)).trans v71) (by push_cast; omega)
  · exact alias_eq a5 ((hb _ (by decide) (by decide)).trans v72) (by push_cast; omega)
  · exact alias_eq a6 ((hb _ (by decide) (by decide)).trans v73) (by push_cast; omega)
  · exact alias_eq a7 ((hb _ (by decide) (by decide)).trans v74) (by push_cast; omega)
  · exact alias_eq a8 ((hb _ (by decide) (by decide)).trans v75) (by push_cast; omega)

omit [Host] in
/-- **The bounds' checks pass.** -/
theorem pair_checks [Kraken.Labels] (h : Hyp x A I) {E : Env} {d : MachineData} (hP : P159 x A I t p E.vars d) :
    ∀ c ∈ [(Sym.bin .shr .W64 tS (.lit 4), Sym.var 46), (tS, .var 48), (tS, .var 50), (tS, .var 52), (ad tS (.lit 1), .var 48), (ad tS (.lit 1), .var 50),
      (ad tS (.lit 1), .var 52)], ¬ (SBool.not (.cmp .ult .W64 c.1 c.2)).eval E = true := by
  have hn := h.nums hP.t2
  have hpp := hP.hp
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, l1, l2, l3, l4, -, -, -, -, -, -, -, w8, w9, w10, w11⟩ := h.src_inv
  obtain ⟨-, -, -, -, -, c46, c48', c50, c52⟩ := (Holds.vals hP.cs)
  have a0 : tS.eval E = BitVec.ofNat 64 (1024 * t + 2 * p) := nv_add hP.g60 hP.g65
  have a1 : (Sym.bin .shr .W64 tS (.lit 4)).eval E = BitVec.ofNat 64 ((1024 * t + 2 * p) / 16) := nv_shr a0 (by omega) (by decide)
  have a2 : (ad tS (.lit 1)).eval E = BitVec.ofNat 64 (1024 * t + 2 * p + 1) := nv_add a0 (nv_lit 1)
  unfold NoWrap at w8 w9 w10 w11
  have bad : ∀ {a b : Sym} {y z : Nat}, a.eval E = BitVec.ofNat 64 y → b.eval E = BitVec.ofNat 64 z → y < z → z < 2 ^ 64 →
      ¬ (SBool.not (.cmp .ult .W64 a b)).eval E = true := fun ha hb h1 h2 hc ↦ by
    rw [nv_not (nv_lt ha hb (Nat.lt_trans h1 h2) h2), decide_eq_true_eq] at hc
    exact hc h1
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bad a1 c46 (by omega) (by omega)
  · exact bad a0 c48' (by omega) (by omega)
  · exact bad a0 c50 (by omega) (by omega)
  · exact bad a0 c52 (by omega) (by omega)
  · exact bad a2 c48' (by omega) (by omega)
  · exact bad a2 c50 (by omega) (by omega)
  · exact bad a2 c52 (by omega) (by omega)

/-- The walk's leaf into the code. -/
theorem enter_leaf (h : Hyp x A I) {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k x.m0 x.fsz x.Out noH c159 (P159 x A I t p) g st)
    (hm : Match (c159.envAt k g st.data) w159.S6 st1.data) (hpc : st1.pc = Host.addrOf (k + c188'.i)) : AtC k x c188' (Q188 x A I t p) st1 := by
  have hP := hA.p
  have hR := h.regsS hP.cs (B := c159) (by decide +kernel)
  obtain ⟨hK, hS⟩ := h.leafS hA hR hm (edgeC_low k159_188).1
  have hQ : Q188 x A I t p (gOf pairσ (c159.envAt k g st.data)) st1.data :=
    Q188.mk' h (E := c159.envAt k g st.data) hP (hK hP.keep) (h.rowsF hS hP.rows)
  have hR' := h.regsP (by decide) (hQ.objs h) (B := c188') (by decide +kernel)
  have hsv : ∀ j < 90, ¬ (70 ≤ j ∧ j < 76) → sv pairσ j = .var j := by decide +kernel
  have hal := pair_alias h (E := c159.envAt k g st.data) (E' := c188'.envAt k (gOf pairσ (c159.envAt k g st.data)) st1.data) hP
    (fun j h1 h2 ↦ by show (sv pairσ j).eval _ = _; rw [hsv j h1 h2]; rfl) fun r h1 h2 ↦ by interval_cases r <;> rfl
  exact ⟨gOf pairσ (c159.envAt k g st.data), edgeX h.toGood hA hR hm hpc k159_188 (by rw [h.hfsz]; rfl) hR' hal hQ⟩

/-- **Into the pair's code.** -/
theorem enter (hp : Placed code k) (h : Hyp x A I) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c159 (P159 x A I t p) g st) : Eventually tr (AtC k x c188' (Q188 x A I t p)) st := by
  have hR := h.regsS hA.p.cs (B := c159) (by decide +kernel)
  have hb := pair_checks h (E := c159.envAt k g st.data) hA.p
  refine At2.walkR hl hp hA (hR.cutIn h.toGood hA.fixed) w159 ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (enter_leaf h hA hm hpc), trivial⟩
  · exact fun _ ⟨_, hc, _⟩ ↦ (hb _ (List.mem_of_getElem? (i := 0) rfl) hc.1).elim
  · exact fun _ ⟨_, hc, _⟩ ↦ (hb _ (List.mem_of_getElem? (i := 1) rfl) hc.1).elim
  · exact fun _ ⟨_, hc, _⟩ ↦ (hb _ (List.mem_of_getElem? (i := 2) rfl) hc.1).elim
  · exact fun _ ⟨_, hc, _⟩ ↦ (hb _ (List.mem_of_getElem? (i := 3) rfl) hc.1).elim
  · exact fun _ ⟨_, hc, _⟩ ↦ (hb _ (List.mem_of_getElem? (i := 4) rfl) hc.1).elim
  · exact fun _ ⟨_, hc, _⟩ ↦ (hb _ (List.mem_of_getElem? (i := 5) rfl) hc.1).elim
  · exact fun _ ⟨_, hc, _⟩ ↦ (hb _ (List.mem_of_getElem? (i := 6) rfl) hc.1).elim

/-- **The pair's inputs named.** -/
theorem names (h : Hyp x A I) {g : Nat → BitVec 64} {st1 : MachineState} (hA' : At2 k x.m0 x.fsz x.Out noH c188' (Q188 x A I t p) g st1) :
    ∃ g', At2 k x.m0 x.fsz x.Out noH c188 (Q188 x A I t p) g' st1 ∧ Els I g' (1024 * t + 2 * p) 0 ∧ Els I g' (1024 * t + 2 * p + 1) 1 := by
  have hn := h.nums hA'.p.t2
  have hpp := hA'.p.hp
  obtain ⟨-, -, -, -, -, i1, i2, i3, i4, i5, i6, l1, l2, l3, l4, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := h.src_inv
  obtain ⟨g', hA2, -⟩ := At2.learnAll (fun _ _ _ ↦ Iff.rfl) pairW hA' learn188 fun g' hg' ↦ hA'.p.of_eq fun j hj ↦ hg' j fun w hw e ↦ hj (by
    have hb : ∀ w ∈ pairW, 100 ≤ w.2.2 ∧ w.2.2 < 133 := by decide
    rw [e]; exact hb w hw)
  generalize hs : 1024 * t + 2 * p = s
  have cg : ∀ {B : BitVec 64} {y z : Nat}, y = z → B + BitVec.ofNat 64 y = B + BitVec.ofNat 64 z := fun h ↦ by rw [h]
  have hA2 : At2 k x.m0 x.fsz x.Out noH c188 (Q188 x A I t p) g' st1 := hA2
  have hQ' := hA2.p
  have kn : ∀ {r o j : Nat} {b : BitVec 64}, (r, o, j) ∈ pairW → (c188.envAt k g' st1.data).base r = b → ∀ i < 8,
      st1.data.dmem.get? (b + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf (g' j) i) := fun hw hb i hi ↦ by
    rw [← hb]
    exact hA2.m.known _ (of_decide_eq_true (List.all_eq_true.mp r188 _ hw)) i hi
  have ofs : ∀ {b c : BitVec 64} {o i q : Nat}, b + BitVec.ofNat 64 o = c → c + BitVec.ofNat 64 (8 * q + i) = b + BitVec.ofNat 64 (o + 8 * q + i) :=
    fun h ↦ by rw [← h, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have hK' := hQ'.keep
  have elt : ∀ {a b c : BitVec 64} {m j o r i : Nat} {f : ℕ → F192}, F192sAt x.m0.dmem a m f → NoWrap a (24 * m) →
      (∀ q, InRange a (24 * m) q → (openSrc A x.n I).Rd q) → j < m → (c188.envAt k g' st1.data).base r = b → b + BitVec.ofNat 64 o = c →
      c = a + BitVec.ofNat 64 (24 * j) → (∀ q < 3, (r, o + 8 * q, 100 + 3 * i + q) ∈ pairW) → inG g' i = f j :=
    fun hf hw hR hj hb hc e hin ↦ inG_of (elt_bytes h.toGood hK' hf hw (fun q hq ↦ h.rd (hR q hq)) hj e) fun q hq o' ho ↦ by
      rw [ofs hc]
      exact kn (hin q hq) hb o' ho
  have o0 : ∀ b : BitVec 64, b + BitVec.ofNat 64 0 = b := fun b ↦ BitVec.add_zero b
  have g11 : inG g' 11 = I.gamma := by
    have c1 := hQ'.cs (133, I.gamma.c0) (by simp [cstS, cst, cstH, cstW])
    have c2 := hQ'.cs (134, I.gamma.c1) (by simp [cstS, cst, cstH, cstW])
    have c3 := hQ'.cs (135, I.gamma.c2) (by simp [cstS, cst, cstH, cstW])
    show (⟨g' 133, g' 134, g' 135⟩ : F192) = _
    rw [show g' 133 = _ from c1, show g' 134 = _ from c2, show g' 135 = _ from c3]
  have rmu : ∀ q, InRange (A.claim + 72#64) (24 * 16) q → (openSrc A x.n I).Rd q := fun q hq ↦ .inr (.inl hq)
  have rpk : ∀ q, InRange A.packP (24 * A.packN) q → (openSrc A x.n I).Rd q := fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))
  have req : ∀ q, InRange A.eqP (24 * A.eqN) q → (openSrc A x.n I).Rd q := fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))
  have rin : ∀ q, InRange A.inP (24 * A.inN) q → (openSrc A x.n I).Rd q := fun q hq ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))))
  have rsu : ∀ q, InRange A.sumsP (24 * (2 * A.sumsN)) q → (openSrc A x.n I).Rd q := fun q hq ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (by rw [show 48 * A.sumsN = 24 * (2 * A.sumsN) by omega]; exact hq))))))))))
  have w11' : NoWrap A.sumsP (24 * (2 * A.sumsN)) := by rw [show 24 * (2 * A.sumsN) = 48 * A.sumsN by omega]; exact w11
  have q70 : g' 70 = A.claim + 72#64 + BitVec.ofNat 64 (24 * (s % 16)) := (hs ▸ hQ'.g70).trans (by rw [BitVec.ofNat_add, BitVec.add_assoc])
  have q71 : g' 71 = A.packP + BitVec.ofNat 64 (24 * (s / 16)) := hs ▸ hQ'.g71
  have q72 : g' 72 = A.eqP + BitVec.ofNat 64 (24 * s) := hs ▸ hQ'.g72
  have q73 : g' 73 = A.inP + BitVec.ofNat 64 (24 * s) := hs ▸ hQ'.g73
  have q74 : g' 74 = A.sumsP + BitVec.ofNat 64 (48 * s) := hs ▸ hQ'.g74
  have m1 : (s + 1) % 16 = s % 16 + 1 := by omega
  have d1 : (s + 1) / 16 = s / 16 := by omega
  have su : ∀ j, (2 * j) / 2 = j ∧ (2 * j) % 2 = 0 ∧ (2 * j + 1) / 2 = j ∧ ¬ (2 * j + 1) % 2 = 0 := fun j ↦ by omega
  refine ⟨g', hA2, ⟨?_, ?_, ?_, ?_, ?_, ?_, g11⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, g11⟩⟩
  · exact elt (r := 16) (o := 0) i1 w2 rmu (j := s % 16) (by omega) rfl (o0 _) q70 (by decide)
  · exact elt (r := 17) (o := 0) i2 w8 rpk (j := s / 16) (by omega) rfl (o0 _) q71 (by decide)
  · exact elt (r := 18) (o := 0) i3 w9 req (j := s) (by omega) rfl (o0 _) q72 (by decide)
  · exact elt (r := 19) (o := 0) i4 w10 rin (j := s) (by omega) rfl (o0 _) q73 (by decide)
  · refine (elt (r := 20) (o := 0) i5 w11' rsu (j := 2 * s) (by omega) rfl (o0 _) (q74.trans (cg (by omega))) (by decide)).trans ?_
    simp only [(su s).1, (su s).2.1, ite_true]
  · refine (elt (r := 20) (o := 24) i5 w11' rsu (j := 2 * s + 1) (by omega) rfl rfl (add_off q74 (by omega)) (by decide)).trans ?_
    simp only [(su s).2.2.1, (su s).2.2.2, ite_false]
  · exact elt (r := 16) (o := 24) i1 w2 rmu (j := (s + 1) % 16) (by omega) rfl rfl (add_off q70 (by omega)) (by decide)
  · rw [d1]
    exact elt (r := 17) (o := 0) i2 w8 rpk (j := s / 16) (by omega) rfl (o0 _) q71 (by decide)
  · exact elt (r := 18) (o := 24) i3 w9 req (j := s + 1) (by omega) rfl rfl (add_off q72 (by omega)) (by decide)
  · exact elt (r := 19) (o := 24) i4 w10 rin (j := s + 1) (by omega) rfl rfl (add_off q73 (by omega)) (by decide)
  · refine (elt (r := 20) (o := 48) i5 w11' rsu (j := 2 * (s + 1)) (by omega) rfl rfl (add_off q74 (by omega)) (by decide)).trans ?_
    simp only [(su (s + 1)).1, (su (s + 1)).2.1, ite_true]
  · refine (elt (r := 20) (o := 72) i5 w11' rsu (j := 2 * (s + 1) + 1) (by omega) rfl rfl (add_off q74 (by omega)) (by decide)).trans ?_
    simp only [(su (s + 1)).2.2.1, (su (s + 1)).2.2.2, ite_false]

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12
