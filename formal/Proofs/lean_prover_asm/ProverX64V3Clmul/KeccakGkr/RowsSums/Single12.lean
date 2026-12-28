module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.PairLow12
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Ctl12
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Odd12

/-!
# `Closure12`: past a chunk's pairs, and its last single row

`s705`: a chunk of an even number of rows is done; else its last row is step `s = 1024 t + (its rows) - 1`; `s732`: the code reads the step's inputs
(`enterO`, `namesO`), writes its row (`oddRun`), and goes to the chunk's end: its loop runs once.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C12

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure12 (code)
open ProverAsm.Commit.X64.RunLayers (At2.learnAll)

public section

/-- **The addresses of the single row's elements.** -/
theorem odd_addr [Kraken.Labels] {E : Env} {A : OpenAddrs} {s : Nat} (hsl : s < 2 ^ 64) (h53 : (Sym.var 53).eval E = A.claim)
    (h45 : (Sym.var 45).eval E = A.packP) (h47 : (Sym.var 47).eval E = A.eqP) (h49 : (Sym.var 49).eval E = A.inP) (h51 : (Sym.var 51).eval E = A.sumsP)
    (h76 : (Sym.var 76).eval E = BitVec.ofNat 64 s) (h77 : (Sym.var 77).eval E = BitVec.ofNat 64 (48 * s))
    (h78 : (Sym.var 78).eval E = BitVec.ofNat 64 (24 * s)) :
    (Sym.bin .shr .W64 (.var 76) (.lit 4)).eval E = BitVec.ofNat 64 (s / 16) ∧
    (ad (.var 53) (ml (x3 (.bin .and .W32 (.un .trunc .W32 (.var 76)) (.lit 15))) 8)).eval E = A.claim + BitVec.ofNat 64 (24 * (s % 16)) ∧
    (ad (.var 45) (ml (x3 (.bin .shr .W64 (.var 76) (.lit 4))) 8)).eval E = A.packP + BitVec.ofNat 64 (24 * (s / 16)) ∧
    (ad (.var 78) (.var 47)).eval E = A.eqP + BitVec.ofNat 64 (24 * s) ∧ (ad (.var 78) (.var 49)).eval E = A.inP + BitVec.ofNat 64 (24 * s) ∧
    (ad (.var 77) (.var 51)).eval E = A.sumsP + BitVec.ofNat 64 (48 * s) := by
  have hq : (Sym.bin .shr .W64 (.var 76) (.lit 4)).eval E = BitVec.ofNat 64 (s / 16) := nv_shr h76 hsl (by decide)
  have x3e : ∀ {a : Sym} {y : Nat}, a.eval E = BitVec.ofNat 64 y → (ml (x3 a) 8).eval E = BitVec.ofNat 64 (24 * y) := fun h ↦
    (nv_mul (nv_add h (nv_mul h 2)) 8).trans (num_eq (by omega))
  have hm : (Sym.bin .and .W32 (.un .trunc .W32 (.var 76)) (.lit 15)).eval E = BitVec.ofNat 64 (s % 16) :=
    (nv_and (nv_trunc h76) (by decide) (by decide)).trans (num_eq (by rw [and15]; omega))
  have cg : ∀ {B : BitVec 64} {y z : Nat}, y = z → B + BitVec.ofNat 64 y = B + BitVec.ofNat 64 z := fun h ↦ by rw [h]
  exact ⟨hq, (pv_add (pv_zero h53) (x3e hm)).trans (cg (by omega)), (pv_add (pv_zero h45) (x3e hq)).trans (cg (by omega)),
    pv_add' h78 (pv_zero h47), pv_add' h78 (pv_zero h49), pv_add' h77 (pv_zero h51)⟩

section
variable [Kraken.Labels] {x : Cx} {A : OpenAddrs} {I : OpenIn} {t s : Nat}

/-- The inputs' ghosts are not the single row's start's. -/
theorem P732.of_eq {g g' : Nat → BitVec 64} {d : MachineData} (hP : P732 x A I t s g d)
    (e : ∀ j, ¬ (100 ≤ j ∧ j < 133) → g' j = g j) : P732 x A I t s g' d where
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
  hs := hP.hs
  accR i hi h0 := (e _ (by omega)).trans (hP.accR i hi h0)
  accS i hi := (e _ (by omega)).trans (hP.accS i hi)
  rows := hP.rows
  g76 := (e 76 (by decide)).trans hP.g76
  g77 := (e 77 (by decide)).trans hP.g77
  g78 := (e 78 (by decide)).trans hP.g78
  g79 := (e 79 (by decide)).trans hP.g79
  g88 := (e 88 (by decide)).trans hP.g88

/-- At the code's start: the single row, its objects and its address. -/
structure Q751 (x : Cx) (A : OpenAddrs) (I : OpenIn) (t s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop extends P732 x A I t s g d where
  obj : ∀ q ∈ [(70, 24 * 1), (71, 24), (72, 24 * 1), (73, 24 * 1), (74, 48 * 1)], Obj x (g q.1) q.2
  g70 : g 70 = A.claim + BitVec.ofNat 64 (72 + 24 * (s % 16))
  g71 : g 71 = A.packP + BitVec.ofNat 64 (24 * (s / 16))
  g72 : g 72 = A.eqP + BitVec.ofNat 64 (24 * s)
  g73 : g 73 = A.inP + BitVec.ofNat 64 (24 * s)
  g74 : g 74 = A.sumsP + BitVec.ofNat 64 (48 * s)
  g75 : g 75 = x.E.rowsP + BitVec.ofNat 64 (96 * s)

theorem Q751.of_eq {g g' : Nat → BitVec 64} {d : MachineData} (hP : Q751 x A I t s g d)
    (e : ∀ j, ¬ (100 ≤ j ∧ j < 133) → g' j = g j) : Q751 x A I t s g' d :=
  { hP.toP732.of_eq e with
    obj := fun q hq ↦ by
      have hb : ∀ q ∈ [(70, 24 * 1), (71, 24), (72, 24 * 1), (73, 24 * 1), (74, 48 * 1)], ¬ (100 ≤ q.1 ∧ q.1 < 133) := by decide
      rw [e _ (hb q hq)]
      exact hP.obj q hq
    g70 := (e 70 (by decide)).trans hP.g70, g71 := (e 71 (by decide)).trans hP.g71, g72 := (e 72 (by decide)).trans hP.g72
    g73 := (e 73 (by decide)).trans hP.g73, g74 := (e 74 (by decide)).trans hP.g74, g75 := (e 75 (by decide)).trans hP.g75 }

theorem Q751.objs (h : Hyp x A I) {g : Nat → BitVec 64} {d : MachineData} (hQ : Q751 x A I t s g d) : Objs x A I 1 g := by
  have hn := h.nums hQ.t2
  have hs := hQ.hs
  have hnr := h.inv.noWrap.2.2.2.2.2.2.2.2.1
  unfold rowChunk at hs
  refine ⟨hQ.cs, hQ.tag, hQ.obj, fun i hi ↦ ⟨t, hQ.t1, hQ.t2, ?_⟩, ?_⟩
  · rw [hQ.g75]
    exact row_chunk hn.1 (m := 1) (by omega) (by omega) hn.2.2.2.2.1 hi
  · rw [hQ.g75]
    exact (noWrap_sub hnr (by omega) (by decide)).1

end

variable [Host] {x : Cx} {A : OpenAddrs} {I : OpenIn} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {t s : Nat}

/-- The regions' bases. -/
theorem odd_vals (h : Hyp x A I) {E : Env} {d : MachineData} (hP : P732 x A I t s E.vars d) :
    gOf oddσ E 70 = A.claim + BitVec.ofNat 64 (72 + 24 * (s % 16)) ∧ gOf oddσ E 71 = A.packP + BitVec.ofNat 64 (24 * (s / 16)) ∧
    gOf oddσ E 72 = A.eqP + BitVec.ofNat 64 (24 * s) ∧ gOf oddσ E 73 = A.inP + BitVec.ofNat 64 (24 * s) ∧
    gOf oddσ E 74 = A.sumsP + BitVec.ofNat 64 (48 * s) ∧ gOf oddσ E 75 = x.E.rowsP + BitVec.ofNat 64 (96 * s) := by
  have hn := h.nums hP.t2
  have hs := hP.hs
  unfold rowChunk at hs
  obtain ⟨c53, c45, c47, c49, c51, -, -, -, -⟩ := (Holds.vals hP.cs)
  obtain ⟨-, a2, a4, a5, a6, a7⟩ := odd_addr (E := E) (A := A) (s := s) (by omega) c53 c45 c47 c49 c51 hP.g76 hP.g77 hP.g78
  have cg : ∀ {B : BitVec 64} {y z : Nat}, y = z → B + BitVec.ofNat 64 y = B + BitVec.ofNat 64 z := fun h ↦ by rw [h]
  have v70 : gOf oddσ E 70 = A.claim + BitVec.ofNat 64 (72 + 24 * (s % 16)) := (pv_add a2 (nv_lit 72)).trans (cg (by omega))
  have v71 : gOf oddσ E 71 = A.packP + BitVec.ofNat 64 (24 * (s / 16)) := a4
  have v72 : gOf oddσ E 72 = A.eqP + BitVec.ofNat 64 (24 * s) := a5
  have v73 : gOf oddσ E 73 = A.inP + BitVec.ofNat 64 (24 * s) := a6
  have v74 : gOf oddσ E 74 = A.sumsP + BitVec.ofNat 64 (48 * s) := a7
  have v75 : gOf oddσ E 75 = x.E.rowsP + BitVec.ofNat 64 (96 * s) := hP.g79
  exact ⟨v70, v71, v72, v73, v74, v75⟩

/-- **The single row's objects.** -/
theorem Q751.mk' (h : Hyp x A I) {E : Env} {d d' : MachineData} (hP : P732 x A I t s E.vars d) (hK : Keep x d')
    (hr : RowsTo x d'.dmem s) : Q751 x A I t s (gOf oddσ E) d' := by
  have hn := h.nums hP.t2
  have hs := hP.hs
  unfold rowChunk at hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, l1, l2, l3, l4, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := h.src_inv
  obtain ⟨e1, e2⟩ := keepC_eq (x := x) (A := A) (I := I) (σ := oddσ) (by decide +kernel) (env := E)
  obtain ⟨v70, v71, v72, v73, v74, v75⟩ := odd_vals h hP
  have hmu : A.claim + BitVec.ofNat 64 (72 + 24 * (s % 16)) = A.claim + 72#64 + BitVec.ofNat 64 (24 * (s % 16)) := by
    rw [BitVec.ofNat_add, BitVec.add_assoc]
  refine { hP with
    keep := hK, cs := hP.cs.keep e1, tag := e2 ▸ hP.tag, rows := hr, obj := fun q hq ↦ ?_
    accR := fun i hi h0 ↦ by have := hP.accR i hi h0; interval_cases i <;> exact this
    accS := fun i hi ↦ by have := hP.accS i hi; interval_cases i <;> exact this
    g70 := v70, g71 := v71, g72 := v72, g73 := v73, g74 := v74, g75 := v75 }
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
theorem odd_alias (h : Hyp x A I) {E E' : Env} {d : MachineData} (hP : P732 x A I t s E.vars d)
    (hv : ∀ j < 90, ¬ (70 ≤ j ∧ j < 76) → E'.vars j = E.vars j) (hb : ∀ r, 16 ≤ r → r < 22 → E'.base r = gOf oddσ E (54 + r)) :
    ∀ q ∈ alO, q.1.eval E' = E'.base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  have hn := h.nums hP.t2
  have hs := hP.hs
  unfold rowChunk at hs
  obtain ⟨c53, c45, c47, c49, c51, -, -, -, -⟩ := (Holds.vals hP.cs)
  obtain ⟨v70, v71, v72, v73, v74, v75⟩ := odd_vals h hP
  have c : ∀ (j : Nat) {v : BitVec 64}, j < 90 ∧ ¬ (70 ≤ j ∧ j < 76) → E.vars j = v → (Sym.var j).eval E' = v := fun j v hj h ↦ (hv j hj.1 hj.2).trans h
  obtain ⟨-, a2, a4, a5, a6, a7⟩ := odd_addr (E := E') (A := A) (s := s) (by omega) (c 53 (by decide) c53) (c 45 (by decide) c45)
    (c 47 (by decide) c47) (c 49 (by decide) c49) (c 51 (by decide) c51) (c 76 (by decide) hP.g76) (c 77 (by decide) hP.g77) (c 78 (by decide) hP.g78)
  simp only [alO, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
  · exact alias_eq a2 ((hb _ (by decide) (by decide)).trans v70) (by push_cast; omega)
  · exact alias_eq a4 ((hb _ (by decide) (by decide)).trans v71) (by push_cast; omega)
  · exact alias_eq a5 ((hb _ (by decide) (by decide)).trans v72) (by push_cast; omega)
  · exact alias_eq a6 ((hb _ (by decide) (by decide)).trans v73) (by push_cast; omega)
  · exact alias_eq a7 ((hb _ (by decide) (by decide)).trans v74) (by push_cast; omega)
  · exact alias_eq ((hv 79 (by decide) (by decide)).trans hP.g79 : (Sym.var 79).eval E' = _) ((hb _ (by decide) (by decide)).trans v75) (by push_cast; omega)

omit [Host] in
/-- **The bounds' checks pass.** -/
theorem odd_checks [Kraken.Labels] (h : Hyp x A I) {E : Env} {d : MachineData} (hP : P732 x A I t s E.vars d) :
    ∀ c ∈ [(Sym.bin .shr .W64 (.var 76) (.lit 4), Sym.var 46), (.var 76, .var 48), (.var 76, .var 50), (.var 76, .var 52)],
      ¬ (SBool.not (.cmp .ult .W64 c.1 c.2)).eval E = true := by
  have hn := h.nums hP.t2
  have hs := hP.hs
  unfold rowChunk at hs
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, l1, l2, l3, l4, -, -, -, -, -, -, -, w8, w9, w10, w11⟩ := h.src_inv
  obtain ⟨-, -, -, -, -, c46, c48', c50, c52⟩ := (Holds.vals hP.cs)
  have a0 : (Sym.var 76).eval E = BitVec.ofNat 64 s := hP.g76
  have a1 : (Sym.bin .shr .W64 (.var 76) (.lit 4)).eval E = BitVec.ofNat 64 (s / 16) := nv_shr a0 (by omega) (by decide)
  unfold NoWrap at w8 w9 w10 w11
  have bad : ∀ {a b : Sym} {y z : Nat}, a.eval E = BitVec.ofNat 64 y → b.eval E = BitVec.ofNat 64 z → y < z → z < 2 ^ 64 →
      ¬ (SBool.not (.cmp .ult .W64 a b)).eval E = true := fun ha hb h1 h2 hc ↦ by
    rw [nv_not (nv_lt ha hb (Nat.lt_trans h1 h2) h2), decide_eq_true_eq] at hc
    exact hc h1
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact bad a1 c46 (by omega) (by omega)
  · exact bad a0 c48' (by omega) (by omega)
  · exact bad a0 c50 (by omega) (by omega)
  · exact bad a0 c52 (by omega) (by omega)

/-- The walk's leaf into the code. -/
theorem enterO_leaf (h : Hyp x A I) {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k x.m0 x.fsz x.Out noH c732 (P732 x A I t s) g st)
    (hm : Match (c732.envAt k g st.data) w732.S3 st1.data) (hpc : st1.pc = Host.addrOf (k + c751'.i)) : AtC k x c751' (Q751 x A I t s) st1 := by
  have hP := hA.p
  have hR := h.regsS hP.cs (B := c732) (by decide +kernel)
  obtain ⟨hK, hS⟩ := h.leafS hA hR hm (edgeC_low k732_751).1
  have hQ : Q751 x A I t s (gOf oddσ (c732.envAt k g st.data)) st1.data :=
    Q751.mk' h (E := c732.envAt k g st.data) hP (hK hP.keep) (h.rowsF hS hP.rows)
  have hR' := h.regsP (by decide) (hQ.objs h) (B := c751') (by decide +kernel)
  have hsv : ∀ j < 90, ¬ (70 ≤ j ∧ j < 76) → sv oddσ j = .var j := by decide +kernel
  have hal := odd_alias h (E := c732.envAt k g st.data) (E' := c751'.envAt k (gOf oddσ (c732.envAt k g st.data)) st1.data) hP
    (fun j h1 h2 ↦ by show (sv oddσ j).eval _ = _; rw [hsv j h1 h2]; rfl) fun r h1 h2 ↦ by interval_cases r <;> rfl
  exact ⟨gOf oddσ (c732.envAt k g st.data), edgeX h.toGood hA hR hm hpc k732_751 (by rw [h.hfsz]; rfl) hR' hal hQ⟩

/-- **Into the single row's code.** -/
theorem enterO (hp : Placed code k) (h : Hyp x A I) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c732 (P732 x A I t s) g st) : Eventually tr (AtC k x c751' (Q751 x A I t s)) st := by
  have hR := h.regsS hA.p.cs (B := c732) (by decide +kernel)
  have hb := odd_checks h (E := c732.envAt k g st.data) hA.p
  refine At2.walkR hl hp hA (hR.cutIn h.toGood hA.fixed) w732 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (enterO_leaf h hA hm hpc), trivial⟩
  · exact fun _ ⟨_, hc, _⟩ ↦ (hb _ (List.mem_of_getElem? (i := 0) rfl) hc.1).elim
  · exact fun _ ⟨_, hc, _⟩ ↦ (hb _ (List.mem_of_getElem? (i := 1) rfl) hc.1).elim
  · exact fun _ ⟨_, hc, _⟩ ↦ (hb _ (List.mem_of_getElem? (i := 2) rfl) hc.1).elim
  · exact fun _ ⟨_, hc, _⟩ ↦ (hb _ (List.mem_of_getElem? (i := 3) rfl) hc.1).elim

/-- **The single row's inputs named.** -/
theorem namesO (h : Hyp x A I) {g : Nat → BitVec 64} {st1 : MachineState} (hA' : At2 k x.m0 x.fsz x.Out noH c751' (Q751 x A I t s) g st1) :
    ∃ g', At2 k x.m0 x.fsz x.Out noH c751 (Q751 x A I t s) g' st1 ∧ Els I g' s 0 := by
  have hn := h.nums hA'.p.t2
  have hs := hA'.p.hs
  unfold rowChunk at hs
  obtain ⟨-, -, -, -, -, i1, i2, i3, i4, i5, i6, l1, l2, l3, l4, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11⟩ := h.src_inv
  obtain ⟨g', hA2, -⟩ := At2.learnAll (fun _ _ _ ↦ Iff.rfl) oddW hA' learn751 fun g' hg' ↦ hA'.p.of_eq fun j hj ↦ hg' j fun w hw e ↦ hj (by
    have hb : ∀ w ∈ oddW, 100 ≤ w.2.2 ∧ w.2.2 < 133 := by decide
    rw [e]; exact hb w hw)
  have cg : ∀ {B : BitVec 64} {y z : Nat}, y = z → B + BitVec.ofNat 64 y = B + BitVec.ofNat 64 z := fun h ↦ by rw [h]
  have hA2 : At2 k x.m0 x.fsz x.Out noH c751 (Q751 x A I t s) g' st1 := hA2
  have hQ' := hA2.p
  have kn : ∀ {r o j : Nat} {b : BitVec 64}, (r, o, j) ∈ oddW → (c751.envAt k g' st1.data).base r = b → ∀ i < 8,
      st1.data.dmem.get? (b + BitVec.ofNat 64 (o + i)) = some (Sym.byteOf (g' j) i) := fun hw hb i hi ↦ by
    rw [← hb]
    exact hA2.m.known _ (of_decide_eq_true (List.all_eq_true.mp r751 _ hw)) i hi
  have ofs : ∀ {b c : BitVec 64} {o i q : Nat}, b + BitVec.ofNat 64 o = c → c + BitVec.ofNat 64 (8 * q + i) = b + BitVec.ofNat 64 (o + 8 * q + i) :=
    fun h ↦ by rw [← h, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
  have hK' := hQ'.keep
  have elt : ∀ {a b c : BitVec 64} {m j o r i : Nat} {f : ℕ → F192}, F192sAt x.m0.dmem a m f → NoWrap a (24 * m) →
      (∀ q, InRange a (24 * m) q → (openSrc A x.n I).Rd q) → j < m → (c751.envAt k g' st1.data).base r = b → b + BitVec.ofNat 64 o = c →
      c = a + BitVec.ofNat 64 (24 * j) → (∀ q < 3, (r, o + 8 * q, 100 + 3 * i + q) ∈ oddW) → inG g' i = f j :=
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
  have rsu : ∀ q, InRange A.sumsP (24 * (2 * A.sumsN)) q → (openSrc A x.n I).Rd q := fun q hq ↦
    .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (by rw [show 48 * A.sumsN = 24 * (2 * A.sumsN) by omega]; exact hq))))))))))
  have w11' : NoWrap A.sumsP (24 * (2 * A.sumsN)) := by rw [show 24 * (2 * A.sumsN) = 48 * A.sumsN by omega]; exact w11
  have su : (2 * s) / 2 = s ∧ (2 * s) % 2 = 0 ∧ (2 * s + 1) / 2 = s ∧ ¬ (2 * s + 1) % 2 = 0 := by omega
  refine ⟨g', hA2, ⟨?_, ?_, ?_, ?_, ?_, ?_, g11⟩⟩
  · exact elt (r := 16) (o := 0) i1 w2 (fun q hq ↦ .inr (.inl hq)) (j := s % 16) (by omega) rfl (o0 _)
      (hQ'.g70.trans (by rw [BitVec.ofNat_add, BitVec.add_assoc])) (by decide)
  · exact elt (r := 17) (o := 0) i2 w8 (fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))) (j := s / 16) (by omega) rfl (o0 _)
      hQ'.g71 (by decide)
  · exact elt (r := 18) (o := 0) i3 w9 (fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq))))))))) (j := s) (by omega) rfl (o0 _)
      hQ'.g72 (by decide)
  · exact elt (r := 19) (o := 0) i4 w10 (fun q hq ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl hq)))))))))) (j := s) (by omega) rfl
      (o0 _) hQ'.g73 (by decide)
  · refine (elt (r := 20) (o := 0) i5 w11' rsu (j := 2 * s) (by omega) rfl (o0 _) (hQ'.g74.trans (cg (by omega))) (by decide)).trans ?_
    simp only [su.1, su.2.1, ite_true]
  · refine (elt (r := 20) (o := 24) i5 w11' rsu (j := 2 * s + 1) (by omega) rfl rfl
      (add_off hQ'.g74 (by omega)) (by decide)).trans ?_
    simp only [su.2.2.1, su.2.2.2, ite_false]

/-- **What the single row's code leaves**: the rows with it. -/
theorem odd_end (h : Hyp x A I) {d0 : DataMem} {g0 g1 : Nat → BitVec 64} {d : MachineData} {st1 : MachineState} (hQ : Q751 x A I t s g0 d) (hd : d.dmem = d0)
    (hE0 : Els I g0 s 0) (hA1 : At2 k x.m0 x.fsz x.Out noH c932 (PB x (elG g0) 75 1 d0 g0 e932) g1 st1) : RowsTo x st1.data.dmem (s + 1) := by
  have hP := hA1.p
  have hn := h.nums hQ.t2
  have hs := hQ.hs
  unfold rowChunk at hs
  have hr0 : rowOf (elG g0) [24, 3, 5, 28] = x.src.row s := (row_el.1 hE0).trans (by rw [h.hsrc])
  have g26 : g0 26 = x.sl := hQ.cs (26, x.sl) (by simp [cstS, cst, cstH, cstW])
  have hch := hP.ch
  rw [g26, ← hd] at hch
  refine (rows_before h.toGood hQ.g75 (m := 1) (by omega) hch hQ.rows).ext (m := 1) fun j hj i hi ↦ ?_
  have hk := hA1.m.known _ (of_decide_eq_true (List.all_eq_true.mp r932 j (List.mem_range.mpr (by omega)))) i hi
  have hbs : (c932.envAt k g1 st1.data).base 21 = x.E.rowsP + BitVec.ofNat 64 (96 * s) := (hP.low 75 (by decide)).trans hQ.g75
  rw [hbs, BitVec.add_assoc, ← BitVec.ofNat_add] at hk
  have hv : g1 (gr932 j) = rowW (x.src.row (s + j / 12)) (j % 12) := by
    have h3 := outC_rows (den_D g0) hP.tab o932 (i := j) hj
    have e : j / 12 = 0 := by omega
    rw [e] at h3 ⊢
    exact h3.trans (congrArg (rowW · _) hr0)
  exact hk.trans (congrArg (fun v ↦ some (Sym.byteOf v i)) hv)

/-- **The last single row.** -/
theorem s732 (hp : Placed code k) (h : Hyp x A I) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c732 (P732 x A I t s) g st) : Eventually tr (AtC k x c84 (P84 x A I t)) st := by
  refine Eventually.bindR (enterO hp h hl hA) fun st0 ⟨_, hA0⟩ ↦ ?_
  obtain ⟨g0, hA0, hE0⟩ := namesO h hA0
  have hQ := hA0.p
  have hO := hQ.objs h
  have hn := h.nums hQ.t2
  have hs := hQ.hs
  refine Eventually.bindR (oddRun (d0 := st0.data.dmem) hp h hl hO (withP hA0 ⟨hQ.keep, fun _ _ ↦ rfl, look_nil, .refl _ _⟩)) fun st1 ⟨g1, hA1⟩ ↦ ?_
  have hP := hA1.p
  have l : ∀ j, j < 200 → g1 j = g0 j := hP.low
  have hrows := odd_end h hQ rfl hE0 hA1
  have hB : Base x A I g1 st1.data := ⟨hP.keep, (hO.of_eq hP.low).cs, (hO.of_eq hP.low).tag⟩
  have hR1 := h.regsP (by decide) (hO.of_eq hP.low) (B := c932) (by decide +kernel)
  -- the loop runs once
  have ev {b : Bool} (hc : SBool.eval (c932.envAt k g1 st1.data) (.not (.cmp .eq .W64 (ad (.lit 96) (.var 79)) (.var 88))) = b) : b = false := by
    rw [← hc]
    show (!SBool.eval _ _) = _
    have e1 : (ad (.lit 96) (.var 79)).eval (c932.envAt k g1 st1.data) = x.E.rowsP + BitVec.ofNat 64 (96 + 96 * s) :=
      pv_add' (nv_lit 96) ((l 79 (by decide)).trans hQ.g79 : (Sym.var 79).eval (c932.envAt k g1 st1.data) = _)
    have e2 : (Sym.var 88).eval (c932.envAt k g1 st1.data) = _ := (l 88 (by decide)).trans hQ.g88
    rw [ProverAsm.Bus.X64.Sort.ev_eq, e1, e2, Nat.add_comm 96]
    simp
  refine At2.walkR hl hp hA1 (hR1.cutIn h.toGood hA1.fixed) w932 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st2 ⟨-, hc, -⟩
    exact absurd (ev hc.1) (by decide)
  · rintro st2 ⟨hm, -, hpc⟩
    refine .done _ ⟨_, h.edgeS (B := c84) hA1 hB hR1 hm hpc k932_84 (by decide +kernel) (by decide +kernel) fun hB' hN ↦ ?_⟩
    exact { hB' with
      g62 := (l 62 (by decide)).trans hQ.g62, g57 := (l 57 (by decide)).trans hQ.g57, g56 := (l 56 (by decide)).trans hQ.g56
      g58 := (l 58 (by decide)).trans hQ.g58, g59 := (l 59 (by decide)).trans hQ.g59, g60 := (l 60 (by decide)).trans hQ.g60
      t1 := hQ.t1, t2 := hQ.t2
      accR := fun i hi h0 ↦ (l _ (by omega)).trans (hQ.accR i hi h0)
      accS := fun i hi ↦ (l _ (by omega)).trans (hQ.accS i hi)
      rows := by rw [← hs]; exact hN _ hrows }

/-- **Past a chunk's pairs.** -/
theorem s705 (hp : Placed code k) (h : Hyp x A I) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c705 (P705 x A I t) g st) :
    Eventually tr (fun st' ↦ AtC k x c84 (P84 x A I t) st' ∨ ∃ s, AtC k x c732 (P732 x A I t s) st') st := by
  have hP := hA.p
  have hB := hP.toBase
  have hR := h.regsS hB.cs (B := c705) (by decide +kernel)
  have hn := h.nums hP.t2
  have vv : ∀ {j : Nat} {v : BitVec 64}, g j = v → (Sym.var j).eval (c705.envAt k g st.data) = v := fun h ↦ h
  generalize hlen : chunkLen x.n t = m at hn
  have g64 := vv (hlen ▸ hP.g64)
  have g61 := vv (hlen ▸ hP.g61)
  have hc8 : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 64) (.lit 1)) (.lit 0)).eval (c705.envAt k g st.data) = decide (m % 2 = 0) := by
    have := nv_and (w := .W8) (m := 1) g64 (by decide) (by decide)
    rw [Nat.and_one_is_mod] at this
    exact nv_eq8 this (nv_lit 0) (by omega) (by decide)
  refine At2.walkR hl hp hA (hR.cutIn h.toGood hA.fixed) w705 ⟨trivial, trivial, trivial⟩ ⟨?_, ?_, trivial⟩
  · rintro st1 ⟨hm, hc, hpc⟩
    have h0 : m % 2 = 0 := of_decide_eq_true (hc8.symm.trans hc.1)
    refine .done _ (.inl ⟨_, h.edgeS (B := c84) hA hB hR hm hpc k705_84 (by decide +kernel) (by decide +kernel) fun hB' hN ↦ ?_⟩)
    exact { hB' with
      g62 := hP.g62, g57 := hP.g57, g56 := hP.g56, g58 := hP.g58, g59 := hP.g59, g60 := hP.g60, t1 := hP.t1, t2 := hP.t2
      accR := hP.accR, accS := hP.accS
      rows := by
        have := hN _ hP.rows
        rwa [hlen, show 2 * (m / 2) = m by omega, ← hlen] at this }
  · rintro st1 ⟨hm, hc, hpc⟩
    have h1 : ¬ m % 2 = 0 := of_decide_eq_false (hc8.symm.trans hc.1)
    obtain ⟨k1, k2⟩ := even_masks m (by omega)
    have e1 := nv_and (w := .W64) (m := 18446744073709551614) g64 (by decide) (by decide)
    have e2 := nv_and (w := .W64) (m := 144115188075855870) g64 (by decide) (by decide)
    rw [k1] at e1
    rw [k2] at e2
    have e79 := (pv_add' (nv_shl (nv_add e2 (nv_mul e2 2)) (n := 5) (by decide)) (vv hP.g54)).trans
      (congrArg _ (num_eq (show (2 * (m / 2) + 2 * (m / 2) * 2) * 2 ^ 5 + 96 * (1024 * t) = 96 * (1024 * t + 2 * (m / 2)) by omega)))
    refine .done _ (.inr ⟨1024 * t + 2 * (m / 2), _, h.edgeS (B := c732) hA hB hR hm hpc k705_732 (by decide +kernel) (by decide +kernel) fun hB' hN ↦ ?_⟩)
    exact { hB' with
      g62 := hP.g62, g57 := hP.g57, g56 := hP.g56, g58 := hP.g58, g59 := hP.g59, g60 := hP.g60, t1 := hP.t1, t2 := hP.t2
      hs := by rw [hlen]; unfold rowChunk; omega
      accR := fun i hi h0 ↦ by have := hP.accR i hi h0; interval_cases i <;> exact this
      accS := fun i hi ↦ by have := hP.accS i hi; interval_cases i <;> exact this
      rows := by
        have := hN _ hP.rows
        rwa [hlen] at this
      g76 := (nv_add (nv_shl (vv hP.g62) (by decide)) e1).trans (num_eq (by omega))
      g77 := (nv_add (vv hP.g57) (nv_shl g61 (by decide))).trans (num_eq (by omega))
      g78 := (nv_add (vv hP.g56) (nv_shl g61 (by decide))).trans (num_eq (by omega))
      g79 := e79
      g88 := by
        refine Eq.trans (b := if (SBool.cmp .eq .W8 (.bin .and .W8 (.var 64) (.lit 1)) (.lit 0)).eval (c705.envAt k g st.data) then _ else _) rfl ?_
        rw [hc8]
        simp only [h1, decide_false, Bool.false_eq_true, ite_false]
        exact pv_add e79 (nv_lit 96) }

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C12
