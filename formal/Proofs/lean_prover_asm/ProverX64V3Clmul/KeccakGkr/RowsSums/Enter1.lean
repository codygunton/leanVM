module

public import ProverX64V3Clmul.KeccakGkr.RowsSums.Row1
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Ctl1
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Pair1
import all ProverX64V3Clmul.KeccakGkr.RowsSums.Odd1

/-!
# `Closure1`: into the code of a pair of rows, and of the last single row

`pair_addr`: the addresses; `enter`, `enterO`: the bounds' checks pass; `names`, `namesO`: the inputs' ghosts.
-/

namespace ProverX64V3Clmul.KeccakGkr.RowsSums.C1

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift)
open ProverX64V3Clmul.KeccakGkr.OpenRowsAndSumsClosure1 (code)
open ProverAsm.Commit.X64.RunLayers (At2.learnAll)

public section

section
variable [Kraken.Labels] {x : Cx} {A : PairsIn} {t p s : Nat}

omit [Kraken.Labels] in
/-- The inputs' ghosts are not `cstS`'s. -/
theorem keysS_in : ∀ j ∈ keysS, ¬ (103 ≤ j ∧ j < 151) := by decide

theorem Holds.names {g g' : Nat → BitVec 64} (h : Holds g (cstS x A)) (e : ∀ j, ¬ (103 ≤ j ∧ j < 151) → g' j = g j) : Holds g' (cstS x A) :=
  h.keep fun q hq ↦ e _ (keysS_in _ (by
    have hk : (cstS x A).map (·.1) ++ [80] = keysS := rfl
    rw [← hk]; exact List.mem_append_left _ (List.mem_map_of_mem hq)))

/-- The inputs' ghosts are not the pair's start's. -/
theorem P150.of_eq {g g' : Nat → BitVec 64} {d : MachineData} (hP : P150 x A t p g d) (e : ∀ j, ¬ (103 ≤ j ∧ j < 151) → g' j = g j) :
    P150 x A t p g' d where
  keep := hP.keep
  cs := (Holds.names hP.cs) e
  tag := (e 80 (by decide)).symm ▸ hP.tag
  g62 := (e 62 (by decide)).trans hP.g62
  g57 := (e 57 (by decide)).trans hP.g57
  g56 := (e 56 (by decide)).trans hP.g56
  g58 := (e 58 (by decide)).trans hP.g58
  g59 := (e 59 (by decide)).trans hP.g59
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
  g67 := (e 67 (by decide)).trans hP.g67

theorem P806.of_eq {g g' : Nat → BitVec 64} {d : MachineData} (hP : P806 x A t s g d) (e : ∀ j, ¬ (103 ≤ j ∧ j < 151) → g' j = g j) :
    P806 x A t s g' d where
  keep := hP.keep
  cs := (Holds.names hP.cs) e
  tag := (e 80 (by decide)).symm ▸ hP.tag
  g62 := (e 62 (by decide)).trans hP.g62
  g57 := (e 57 (by decide)).trans hP.g57
  g56 := (e 56 (by decide)).trans hP.g56
  g58 := (e 58 (by decide)).trans hP.g58
  g59 := (e 59 (by decide)).trans hP.g59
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

/-- The regions of the code of `n` rows from step `s` on. -/
structure Rg (x : Cx) (A : PairsIn) (s : Nat) (g : Nat → BitVec 64) : Prop where
  g70 : g 70 = A.pp + BitVec.ofNat 64 (192 * s)
  g71 : g 71 = x.E.rowsP + BitVec.ofNat 64 (96 * s)

omit [Kraken.Labels] in
theorem Rg.of_eq {g g' : Nat → BitVec 64} (h : Rg x A s g) (e : ∀ j, ¬ (103 ≤ j ∧ j < 151) → g' j = g j) : Rg x A s g' :=
  ⟨(e 70 (by decide)).trans h.g70, (e 71 (by decide)).trans h.g71⟩

/-- **The objects of the code of `n` rows**, steps of chunk `t`. -/
theorem Rg.objs (h : Hyp x A) {g : Nat → BitVec 64} (hR : Rg x A s g) (hc : Holds g (cstS x A)) (ht : Tag x (g 80)) (t1 : x.c.start ≤ t)
    (t2 : t < x.c.stop) {n : Nat} (h0 : 0 < n) (hs : 1024 * t ≤ s) (hsn : s + n ≤ 1024 * t + chunkLen x.n t) : Objs x A n g := by
  have hn := h.nums t2
  have hnr := h.inv.noWrap.2.2.2.2.2.2.2.2.1
  obtain ⟨-, -, -, -, h2, -, -, w3, -⟩ := h.src_inv
  refine ⟨hc, ht, ?_, fun i hi ↦ ⟨t, t1, t2, ?_⟩, ?_⟩
  · rw [hR.g70]
    exact obj_sub w3 (by omega) (by omega) fun q hq ↦ h.rd (.inr (.inr (.inl hq)))
  · rw [hR.g71]
    exact row_chunk hn.1 hs hsn hn.2.2.2.2.1 hi
  · rw [hR.g71]
    exact (noWrap_sub hnr (by omega) (by omega)).1

/-- **The addresses of a pair's rows**, as the code computes them. -/
theorem pair_addr {E : Env} {R : BitVec 64} (h45 : (Sym.var 45).eval E = A.pp) (h66 : (Sym.var 66).eval E = BitVec.ofNat 64 (98304 * t + 188 + 192 * p))
    (h67 : (Sym.var 67).eval E = R + BitVec.ofNat 64 (96 * (1024 * t) + 192 * p)) :
    (ad (.var 45) (ml (.var 66) 2)).eval E = A.pp + BitVec.ofNat 64 (192 * (1024 * t + 2 * p) + 376) ∧
      (Sym.var 67).eval E = R + BitVec.ofNat 64 (96 * (1024 * t + 2 * p)) :=
  ⟨(pv_add (pv_zero h45) (nv_mul h66 2)).trans (congrArg _ (num_eq (by omega))), h67.trans (congrArg _ (num_eq (by omega)))⟩

/-- **A bound's check passes.** -/
theorem check {E : Env} {a b : Sym} {y z : Nat} (ha : a.eval E = BitVec.ofNat 64 y) (hb : b.eval E = BitVec.ofNat 64 z) (h1 : y < z) (h2 : z < 2 ^ 64) :
    ¬ (SBool.not (.cmp .ult .W64 a b)).eval E = true := fun hc ↦ by
  rw [nv_not (nv_lt ha hb (Nat.lt_trans h1 h2) h2), decide_eq_true_eq] at hc
  exact hc h1

/-- The first row of `pairs` that step `s` reads, and the next, are within it. -/
theorem pairs_len (h : Hyp x A) : 2 * x.n ≤ A.P ∧ A.P < 2 ^ 64 := by
  obtain ⟨-, -, -, -, h2, -, -, w3, -⟩ := h.src_inv
  unfold NoWrap at w3
  omega

end

variable [Host] {x : Cx} {A : PairsIn} {k : Nat} {tr : MachineState → (MachineState → Prop) → Prop} {t p s : Nat}

/-- At a pair's code's start. -/
@[expose] def Q164 [Kraken.Labels] (x : Cx) (A : PairsIn) (t p : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  P150 x A t p g d ∧ Rg x A (1024 * t + 2 * p) g

omit [Host] in
theorem Q164.objs [Kraken.Labels] (h : Hyp x A) {g : Nat → BitVec 64} {d : MachineData} (hQ : Q164 x A t p g d) : Objs x A 2 g := by
  have hpp := hQ.1.hp
  exact hQ.2.objs h hQ.1.cs hQ.1.tag hQ.1.t1 hQ.1.t2 (by decide) (by omega) (by omega)

omit [Host] in
/-- The regions' bases. -/
theorem pair_rg [Kraken.Labels] (h : Hyp x A) {E : Env} {d : MachineData} (hP : P150 x A t p E.vars d) : Rg x A (1024 * t + 2 * p) (gOf pairσ E) := by
  have hn := h.nums hP.t2
  have hpp := hP.hp
  obtain ⟨c45, -⟩ := (Holds.vals hP.cs)
  obtain ⟨a1, a2⟩ := pair_addr (E := E) (A := A) c45 hP.g66 hP.g67
  exact ⟨(pv_neg a1 (c := 376) (by omega) (by decide)).trans (congrArg _ (num_eq (by omega))), a2⟩

/-- The walk's leaf into the code. -/
theorem enter_leaf (h : Hyp x A) {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k x.m0 x.fsz x.Out noH c150 (P150 x A t p) g st)
    (hm : Match (c150.envAt k g st.data) w150.S3 st1.data) (hpc : st1.pc = Host.addrOf (k + c164'.i)) : AtC k x c164' (Q164 x A t p) st1 := by
  have hP := hA.p
  have hR := h.regsS hP.cs (B := c150) (by decide +kernel)
  obtain ⟨hK, hS⟩ := h.leafS hA hR hm (edgeC_low k150_164).1
  obtain ⟨e1, e2⟩ := keepC_eq (x := x) (A := A) (σ := pairσ) (by decide +kernel) (env := c150.envAt k g st.data)
  have hrg := pair_rg h (E := c150.envAt k g st.data) hP
  have hQ : Q164 x A t p (gOf pairσ (c150.envAt k g st.data)) st1.data := ⟨{ hP with
    keep := hK hP.keep, cs := hP.cs.keep e1, tag := e2 ▸ hP.tag, rows := h.rowsF hS hP.rows
    accR := fun i hi ↦ by have := hP.accR i hi; interval_cases i <;> exact this
    accS := fun i hi ↦ by have := hP.accS i hi; interval_cases i <;> exact this }, hrg⟩
  have hR' := h.regsP (by decide) (hQ.objs h) (B := c164') (by decide +kernel)
  have hsv : ∀ j ∈ [45, 66, 67], sv pairσ j = .var j := by decide +kernel
  have c : ∀ {j : Nat} {v : BitVec 64}, j ∈ [45, 66, 67] → g j = v →
      (Sym.var j).eval (c164'.envAt k (gOf pairσ (c150.envAt k g st.data)) st1.data) = v := fun {j v} hj hv ↦ by
    show (sv pairσ j).eval _ = _
    rw [hsv j hj]
    exact hv
  obtain ⟨a1, a2⟩ := pair_addr (E := c164'.envAt k (gOf pairσ (c150.envAt k g st.data)) st1.data) (A := A) (c (by decide) (Holds.vals hP.cs).1)
    (c (by decide) hP.g66) (c (by decide) hP.g67)
  refine ⟨gOf pairσ (c150.envAt k g st.data), edgeX h.toGood hA hR hm hpc k150_164 (by rw [h.hfsz]; rfl) hR' (fun q hq ↦ ?_) hQ⟩
  simp only [alP, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact alias_eq a1 hrg.g70 (by push_cast; omega)
  · exact alias_eq a2 hrg.g71 (by push_cast; omega)

/-- **Into the pair's code.** -/
theorem enter (hp : Placed code k) (h : Hyp x A) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c150 (P150 x A t p) g st) : Eventually tr (AtC k x c164' (Q164 x A t p)) st := by
  have hP := hA.p
  have hR := h.regsS hP.cs (B := c150) (by decide +kernel)
  have hn := h.nums hP.t2
  have hpp := hP.hp
  obtain ⟨l1, l2⟩ := pairs_len h
  have c46 : (Sym.var 46).eval (c150.envAt k g st.data) = BitVec.ofNat 64 A.P := (Holds.vals hP.cs).2.1
  have a0 : (Sym.var 65).eval (c150.envAt k g st.data) = BitVec.ofNat 64 (2048 * t + 4 * p) := hP.g65
  have b0 := check a0 c46 (by omega) l2
  have b1 := check (nv_add a0 (nv_lit 1)) c46 (by omega) l2
  have b2 := check (nv_add a0 (nv_lit 2)) c46 (by omega) l2
  have b3 := check (nv_add a0 (nv_lit 3)) c46 (by omega) l2
  exact At2.walkR hl hp hA (hR.cutIn h.toGood hA.fixed) w150 ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ (b0 hc.1).elim, fun _ ⟨_, hc, _⟩ ↦ (b1 hc.1).elim, fun _ ⟨_, hc, _⟩ ↦ (b2 hc.1).elim, fun _ ⟨_, hc, _⟩ ↦ (b3 hc.1).elim,
      fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (enter_leaf h hA hm hpc), trivial⟩

/-- **The pair's inputs named.** -/
theorem names (h : Hyp x A) {g : Nat → BitVec 64} {st1 : MachineState} (hA' : At2 k x.m0 x.fsz x.Out noH c164' (Q164 x A t p) g st1) :
    ∃ g', At2 k x.m0 x.fsz x.Out noH c164 (Q164 x A t p) g' st1 ∧ Els A g' (1024 * t + 2 * p) 0 ∧ Els A g' (1024 * t + 2 * p + 1) 8 := by
  have hn := h.nums hA'.p.1.t2
  have hpp := hA'.p.1.hp
  obtain ⟨g', hA2, -⟩ := At2.learnAll (fun _ _ _ ↦ Iff.rfl) (pairW 4) hA' learn164 fun g' hg' ↦ by
    have e : ∀ j, ¬ (103 ≤ j ∧ j < 151) → g' j = g j := fun j hj ↦ hg' j fun w hw e ↦ hj (by
      have hb : ∀ w ∈ pairW 4, 103 ≤ w.2.2 ∧ w.2.2 < 151 := by decide +kernel
      rw [e]; exact hb w hw)
    exact ⟨hA'.p.1.of_eq e, hA'.p.2.of_eq e⟩
  have hA2 : At2 k x.m0 x.fsz x.Out noH c164 (Q164 x A t p) g' st1 := hA2
  have hE := els_of h (g := g') (d := st1.data) hA2.p.1.keep hA2.p.1.cs (s := 1024 * t + 2 * p) (m := 2) (by omega) fun j hj i hi ↦ by
    have := hA2.m.known _ (of_decide_eq_true (List.all_eq_true.mp r164 (13, 8 * j, 103 + j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))) i hi
    rw [show (c164.envAt k g' st1.data).base 13 = A.pp + BitVec.ofNat 64 (192 * (1024 * t + 2 * p)) from hA2.p.2.g70] at this
    exact this
  exact ⟨g', hA2, hE 0 (by decide), hE 1 (by decide)⟩

/-! ## The last single row -/

/-- At the single row's code's start. -/
@[expose] def Q813 [Kraken.Labels] (x : Cx) (A : PairsIn) (t s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop := P806 x A t s g d ∧ Rg x A s g

omit [Host] in
theorem Q813.objs [Kraken.Labels] (h : Hyp x A) {g : Nat → BitVec 64} {d : MachineData} (hQ : Q813 x A t s g d) : Objs x A 1 g := by
  have hs := hQ.1.hs
  have hn := h.nums hQ.1.t2
  unfold rowChunk at hs
  exact hQ.2.objs h hQ.1.cs hQ.1.tag hQ.1.t1 hQ.1.t2 (by decide) (by omega) (by omega)

/-- The walk's leaf into the code. -/
theorem enterO_leaf (h : Hyp x A) {g : Nat → BitVec 64} {st st1 : MachineState} (hA : At2 k x.m0 x.fsz x.Out noH c806 (P806 x A t s) g st)
    (hm : Match (c806.envAt k g st.data) w806.S1 st1.data) (hpc : st1.pc = Host.addrOf (k + c813'.i)) : AtC k x c813' (Q813 x A t s) st1 := by
  have hP := hA.p
  have hR := h.regsS hP.cs (B := c806) (by decide +kernel)
  obtain ⟨hK, hS⟩ := h.leafS hA hR hm (edgeC_low k806_813).1
  obtain ⟨e1, e2⟩ := keepC_eq (x := x) (A := A) (σ := oddσ) (by decide +kernel) (env := c806.envAt k g st.data)
  have a1 : (ad (.var 77) (.var 45)).eval (c806.envAt k g st.data) = A.pp + BitVec.ofNat 64 (192 * s) :=
    pv_add' (show (Sym.var 77).eval (c806.envAt k g st.data) = _ from hP.g77) (pv_zero (show (Sym.var 45).eval (c806.envAt k g st.data) = _ from (Holds.vals hP.cs).1))
  have hrg : Rg x A s (gOf oddσ (c806.envAt k g st.data)) := ⟨a1, hP.g79⟩
  have hQ : Q813 x A t s (gOf oddσ (c806.envAt k g st.data)) st1.data := ⟨{ hP with
    keep := hK hP.keep, cs := hP.cs.keep e1, tag := e2 ▸ hP.tag, rows := h.rowsF hS hP.rows
    accR := fun i hi h0 ↦ by have := hP.accR i hi h0; interval_cases i <;> exact this
    accS := fun i hi ↦ by have := hP.accS i hi; interval_cases i <;> exact this }, hrg⟩
  have hR' := h.regsP (by decide) (hQ.objs h) (B := c813') (by decide +kernel)
  have hsv : ∀ j ∈ [45, 77, 79], sv oddσ j = .var j := by decide +kernel
  have c : ∀ {j : Nat} {v : BitVec 64}, j ∈ [45, 77, 79] → g j = v →
      (Sym.var j).eval (c813'.envAt k (gOf oddσ (c806.envAt k g st.data)) st1.data) = v := fun {j v} hj hv ↦ by
    show (sv oddσ j).eval _ = _
    rw [hsv j hj]
    exact hv
  have a2 : (ad (.var 77) (.var 45)).eval (c813'.envAt k (gOf oddσ (c806.envAt k g st.data)) st1.data) = A.pp + BitVec.ofNat 64 (192 * s) :=
    pv_add' (c (by decide) hP.g77) (pv_zero (c (by decide) (Holds.vals hP.cs).1))
  refine ⟨gOf oddσ (c806.envAt k g st.data), edgeX h.toGood hA hR hm hpc k806_813 (by rw [h.hfsz]; rfl) hR' (fun q hq ↦ ?_) hQ⟩
  simp only [alO, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact alias_eq a2 hrg.g70 (by push_cast; omega)
  · exact alias_eq (c (by decide) hP.g79) hrg.g71 (by push_cast; omega)

/-- **Into the single row's code.** -/
theorem enterO (hp : Placed code k) (h : Hyp x A) (hl : Lift tr x.Rd x.Wr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k x.m0 x.fsz x.Out noH c806 (P806 x A t s) g st) : Eventually tr (AtC k x c813' (Q813 x A t s)) st := by
  have hP := hA.p
  have hR := h.regsS hP.cs (B := c806) (by decide +kernel)
  have hn := h.nums hP.t2
  have hs := hP.hs
  unfold rowChunk at hs
  obtain ⟨l1, l2⟩ := pairs_len h
  have c46 : (Sym.var 46).eval (c806.envAt k g st.data) = BitVec.ofNat 64 A.P := (Holds.vals hP.cs).2.1
  have b0 := check (show (Sym.var 76).eval (c806.envAt k g st.data) = _ from hP.g76) c46 (by omega) l2
  have b1 := check (show (Sym.var 78).eval (c806.envAt k g st.data) = _ from hP.g78) c46 (by omega) l2
  exact At2.walkR hl hp hA (hR.cutIn h.toGood hA.fixed) w806 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun _ ⟨_, hc, _⟩ ↦ (b0 hc.1).elim, fun _ ⟨_, hc, _⟩ ↦ (b1 hc.1).elim, fun st1 ⟨hm, _, hpc⟩ ↦ .done _ (enterO_leaf h hA hm hpc), trivial⟩

/-- **The single row's inputs named.** -/
theorem namesO (h : Hyp x A) {g : Nat → BitVec 64} {st1 : MachineState} (hA' : At2 k x.m0 x.fsz x.Out noH c813' (Q813 x A t s) g st1) :
    ∃ g', At2 k x.m0 x.fsz x.Out noH c813 (Q813 x A t s) g' st1 ∧ Els A g' s 0 := by
  have hn := h.nums hA'.p.1.t2
  have hs := hA'.p.1.hs
  unfold rowChunk at hs
  obtain ⟨g', hA2, -⟩ := At2.learnAll (fun _ _ _ ↦ Iff.rfl) (pairW 2) hA' learn813 fun g' hg' ↦ by
    have e : ∀ j, ¬ (103 ≤ j ∧ j < 151) → g' j = g j := fun j hj ↦ hg' j fun w hw e ↦ hj (by
      have hb : ∀ w ∈ pairW 2, 103 ≤ w.2.2 ∧ w.2.2 < 151 := by decide +kernel
      rw [e]; exact hb w hw)
    exact ⟨hA'.p.1.of_eq e, hA'.p.2.of_eq e⟩
  have hA2 : At2 k x.m0 x.fsz x.Out noH c813 (Q813 x A t s) g' st1 := hA2
  have hE := els_of h (g := g') (d := st1.data) hA2.p.1.keep hA2.p.1.cs (s := s) (m := 1) (by omega) fun j hj i hi ↦ by
    have := hA2.m.known _ (of_decide_eq_true (List.all_eq_true.mp r813 (13, 8 * j, 103 + j) (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩))) i hi
    rw [show (c813.envAt k g' st1.data).base 13 = A.pp + BitVec.ofNat 64 (192 * s) from hA2.p.2.g70] at this
    exact this
  exact ⟨g', hA2, hE 0 (by decide)⟩

end

end ProverX64V3Clmul.KeccakGkr.RowsSums.C1
