module

public import ProverX64V3Clmul.Whir.BasisTerms.RingFacts

/-!
# `Terms::lift`'s blocks: a ring up to its segments

- `walkT`, `goT`, `keep_at`: a walk from a cut and a step to the next, whose own regions are parts of the locals, and the bytes of the locals that a step leaves.
- `w_next`, `z_next`: from the patterns, or from a ring, to the next ring or to the block's end. `y_next`: a ring's window holds the block, or none of its elements.
- `b_s`: the numbers of a ring in its window.
- `s_c`: a segment's row and its place in it, by a division. `c_bk`: the segment's numbers, and the arrays' `memset`s, up to the segment's blocks of `64`.
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.BasisTermsClosure02 (code)
open ProverAsm.Statement.Whir (EsAt)
open ProverAsm.Contract.Whir (lookupTables)

@[expose] public section

/-- The locals' first part. -/
abbrev P0 : List Part := [(42, 1448, 0)]

/-- The places of the words of ring `i`'s entry. -/
def Ent (A : BasisTermsAt) (i : Nat) (g : Nat → BitVec 64) : Prop :=
  ∀ x ∈ [(65, 8), (66, 32), (67, 56), (68, 112), (69, 160)], g x.1 = A.rb + BitVec.ofNat 64 (176 * i + x.2)

/-- **Ring `i`** of block `h`: at its start, in its window, and after it. -/
def Qz (A : BasisTermsAt) (D : Dat) (h i : Nat) (g : Nat → BitVec 64) : Prop := St lR (W A D h i 0 0) g ∧ i < D.rings.length
def Qy (A : BasisTermsAt) (D : Dat) (h i : Nat) (g : Nat → BitVec 64) : Prop := Qz A D h i g ∧ Ent A i g
def Qb (A : BasisTermsAt) (D : Dat) (h i : Nat) (g : Nat → BitVec 64) : Prop :=
  Qy A D h i g ∧ Win (rg D i) h ∧ g 76 = BitVec.ofNat 64 (rg D i).off ∧ g 78 = BitVec.ofNat 64 (1024 * h) ∧ g 79 = BitVec.ofNat 64 (1024 * (h + 1))

/-- **A segment** starts at the element `d`. -/
structure Seg (D : Dat) (h i d : Nat) : Prop where
  ix : i < D.rings.length
  win : Win (rg D i) h
  dvd : segL (rg D i) ∣ d
  lt : d < 1024

/-- The ghosts `l` at a segment. -/
def Qs (A : BasisTermsAt) (D : Dat) (h i d b : Nat) (l : List Nat) (g : Nat → BitVec 64) : Prop := St l (W A D h i d b) g ∧ Seg D h i d

end

public section

variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {rt : Runtime} {k : Nat} {A : BasisTermsAt} {D : Dat} {nB : Nat} {N : New} {c : Claim}
  {m : MachineData} {S h i d b a e : Nat} {dT : DataMem} {B B' : Cut2} {Q Q' : (Nat → BitVec 64) → Prop} {M M' : (Nat → BitVec 64) → DataMem → Prop}
  {g : Nat → BitVec 64} {st st' : MachineState} {rx rx' ex : List (Nat × Nat)} {T T' : List Part} {σ : List (Nat × Sym)} {U : SState}

/-! ## Walks and steps -/

omit [Host] in
theorem parts_loc (h42 : g 42 = locP m) : Parts m P0 g :=
  ⟨fun t ht ↦ by obtain rfl := List.mem_singleton.mp ht; exact ⟨by decide, by decide, h42.trans (BitVec.add_zero _).symm⟩, List.pairwise_singleton ..⟩

/-- **A walk from a cut whose own regions are parts of the locals.** -/
theorem walkT (R : Rn tr rt k A D nB N c m S) (hs : ShapeL L rx (Part.ws T) B) (hA : At k A D nB N c m S B dT a e Q M g st) (hT : Parts m T g)
    (hx : ∀ p ∈ rx, RdReg (Xc A D nB N c m S) (g p.1) p.2) {cuts : List Nat} {lv : List Leaf} (hrun : run code (jumpTable code) cuts B.i B.S = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk (B.envAt k g st.data) k) lv) {G' : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (B.envAt k g st.data) k st' → Eventually tr G' st') lv) : Eventually tr G' st :=
  walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 hx (own_at R.h R.hS hT).own hrun hret cont

/-- **A step to a cut whose own regions are parts of the locals.** -/
theorem goT (R : Rn tr rt k A D nB N c m S) (hs : ShapeL L rx (Part.ws T) B) (hs' : ShapeL L rx' (Part.ws T') B') (hA : At k A D nB N c m S B dT a e Q M g st)
    (hT : Parts m T g) (hm : Match (B.envAt k g st.data) U st'.data) (hpc : st'.pc = Host.addrOf (k + B'.i)) (hok : edgeS L rx (Part.ws T) σ B B' U = true)
    (hT' : Parts m T' (gOf σ (B.envAt k g st.data))) (hx : ∀ p ∈ rx', RdReg (Xc A D nB N c m S) (gOf σ (B.envAt k g st.data) p.1) p.2)
    (hal : ∀ q ∈ B'.aliases, q.1.eval (B'.envAt k (gOf σ (B.envAt k g st.data)) st'.data) =
      (B'.envAt k (gOf σ (B.envAt k g st.data)) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hbd : ∀ q ∈ B'.bounds, (q.1.eval (B'.envAt k (gOf σ (B.envAt k g st.data)) st'.data)).toNat < q.2) (hQ : Q' (gOf σ (B.envAt k g st.data)))
    (hM : M' (gOf σ (B.envAt k g st.data)) st'.data.dmem) : At k A D nB N c m S B' dT a e Q' M' (gOf σ (B.envAt k g st.data)) st' :=
  stepS (M := M') R.h (con_ok R.h) hA hA.p.1 hs hs' hm hpc hok (own_at R.h R.hS hT).1 hx (own_at R.h R.hS hT').own hal hbd hQ hM

/-- **A byte of the locals outside the cut's own parts stays**; the cut's other own regions are elements. -/
theorem keep_at (R : Rn tr rt k A D nB N c m S) (hA : At k A D nB N c m S B dT a e Q M g st) (hs : ShapeL L rx (Part.ws T ++ ex) B) (hT : Parts m T g)
    (hex : ∀ p ∈ ex, WrReg (Xc A D nB N c m S) (g p.1) p.2) (hm : Match (B.envAt k g st.data) U st'.data) (hok : edgeS L rx (Part.ws T ++ ex) σ B B' U = true)
    {x : Nat} (hx : x < 6064) (hn : ∀ t ∈ T, x < t.2.2 ∨ t.2.2 + t.2.1 ≤ x) : st'.data.dmem.get? (lc m x) = st.data.dmem.get? (lc m x) := by
  obtain ⟨e1, p2, p1⟩ := lc_nat R.h R.hS (x := x) (by omega)
  refine unchanged R.h hA hs hm hok (by show _ + 48 < (rspOf m).toNat; omega) fun p hp j hj e' ↦ ?_
  rcases List.mem_append.mp hp with hp | hp
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    obtain ⟨h1, h2, h3⟩ := hT.at_ t ht
    have := hn t ht
    simp only at hj
    have e' : lc m x = lc m (t.2.2 + j) := e'.trans (by rw [show g t.1 = _ from h3, lc, lc, add_ofNat_add])
    have e2 := (lc_nat R.h R.hS (x := t.2.2 + j) (by omega)).1
    rw [← e', e1] at e2
    omega
  · have h3 := ((hex p hp).2.2 j hj).out
    rw [← e'] at h3
    exact R.h.off _ ((R.h.scrR _).2 ⟨by show (rspOf m).toNat - S ≤ _; omega, by show _ < (rspOf m).toNat + 8; omega⟩) (.inr h3)

/-! ## A ring's words -/

omit [Host] in
theorem ring_shape [Kraken.Labels] {d : DataMem} (hs : (jobN A D nB N).Src d) (hi : i < D.rings.length) : (rg D i).Shape (1024 * nB) :=
  hs.2.2.2.2.rings _ (by rw [rg, List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)

omit [Host] in
theorem mem_ring [Kraken.Labels] (hi : i < D.rings.length) {o : BitVec 64 × List Nat} (ho : o ∈ ringObjs A (rg D i) i) : o ∈ objs A D :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ho⟩)

omit [Host] in
theorem mem_rblk [Kraken.Labels] (hi : i < D.rings.length) {o : BitVec 64 × List UInt8} (ho : o ∈ ringBlks A (rg D i) i) : o ∈ blks A D :=
  List.mem_append_right _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, ho⟩)

omit [Host] in
/-- **The two words of a part of the entry.** -/
theorem ring_word [Kraken.Labels] {env : Env} (hs : (jobN A D nB N).Src env.mem0) (hi : i < D.rings.length) {p : BitVec 64} {u v r : Nat} (ho : (p, [u, v]) ∈ ringObjs A (rg D i) i)
    (hb : env.base r = p) : (env.load r 0 8 = BitVec.ofNat 64 u ∧ u < 2 ^ 64) ∧ env.load r 8 8 = BitVec.ofNat 64 v ∧ v < 2 ^ 64 := by
  have h2 := (hs.1 _ (mem_ring (A := A) hi ho)).2
  have w0 : WordAt env.mem0 (p + BitVec.ofNat 64 0) 8 u := h2 0 (by show 0 < 2; decide)
  have w1 : WordAt env.mem0 (p + BitVec.ofNat 64 8) 8 v := h2 1 (by show 1 < 2; decide)
  have l0 := LibcWitness.WordAt.lt64 w0
  have l1 := LibcWitness.WordAt.lt64 w1
  exact ⟨⟨load_word (by rw [hb]) (by rw [toNat_ofNat_of l0]; exact w0), l0⟩, load_word (by rw [hb]) (by rw [toNat_ofNat_of l1]; exact w1), l1⟩

/-- The regions of ring `i`'s entry. -/
theorem rx_ent (R : Rn tr rt k A D nB N c m S) (hi : i < D.rings.length) (hE : Ent A i g) : ∀ p ∈ entryX, RdReg (Xc A D nB N c m S) (g p.1) p.2 := fun p hp ↦ by
  have H : ∀ {q : BitVec 64} {u v : Nat}, (q, [u, v]) ∈ ringObjs A (rg D i) i → RdReg (Xc A D nB N c m S) q 16 := fun h ↦ obj_reg R.h (mem_ring hi h) (Nat.zero_lt_succ _)
  simp only [entryX, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · rw [show g _ = _ from hE (65, 8) (by simp)]; exact H (List.mem_cons_self ..)
  · rw [show g _ = _ from hE (66, 32) (by simp)]; exact H (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  · rw [show g _ = _ from hE (67, 56) (by simp)]; exact H (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
  · rw [show g _ = _ from hE (68, 112) (by simp)]; exact H (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))
  · rw [show g _ = _ from hE (69, 160) (by simp)]
    exact H (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))

omit [Host] in
theorem al_ent [Kraken.Labels] {env : Env} (h63 : env.vars 63 = A.rb + BitVec.ofNat 64 (176 * i))
    (hb : ∀ x ∈ [(13, 8), (14, 32), (15, 56), (16, 112), (17, 160)], env.base x.1 = A.rb + BitVec.ofNat 64 (176 * i + x.2)) :
    ∀ q ∈ entryA 13, q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq ↦ by
  have H : ∀ {x y : Nat} {z : Nat}, env.base x = A.rb + BitVec.ofNat 64 (176 * i + y) →
      (add (.var 63) (.lit (y + z))).eval env = env.base x + BitVec.ofInt 64 (z : Int) := fun {x y z} hx ↦ by
    show BinOp.apply .add .W64 (env.vars 63) (BitVec.ofNat 64 (y + z)) = _
    rw [h63, hx, add64, BitVec.ofInt_natCast, add_ofNat_add, add_ofNat_add, Nat.add_assoc]
  have b0 := hb (13, 8) (by simp)
  have b1 := hb (14, 32) (by simp)
  have b2 := hb (15, 56) (by simp)
  have b3 := hb (16, 112) (by simp)
  have b4 := hb (17, 160) (by simp)
  simp only [entryA, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [H (z := 0) b0, H (z := 8) b0, H (z := 0) b1, H (z := 8) b1, H (z := 0) b2, H (z := 8) b2, H (z := 0) b3, H (z := 8) b3, H (z := 0) b4, H (z := 8) b4]

omit [Host] in
theorem bases_ent (hE : Ent A i g) : ∀ x ∈ [(13, 8), (14, 32), (15, 56), (16, 112), (17, 160)], g (x.1 + 52) = A.rb + BitVec.ofNat 64 (176 * i + x.2) := fun x hx ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  exacts [hE (65, 8) (by simp), hE (66, 32) (by simp), hE (67, 56) (by simp), hE (68, 112) (by simp), hE (69, 160) (by simp)]

/-- The number of the rings. -/
theorem rings_lt (R : Rn tr rt k A D nB N c m S) : D.rings.length < 2 ^ 64 := LibcWitness.WordAt.lt64 ((obj R.h (mem_head 5 (by decide))).2 1 (Nat.le_of_ble_eq_true rfl))

/-! ## To the next ring -/

/-- **From the patterns to the first ring**, or to the block's end. -/
theorem w_next (R : Rn tr rt k A D nB N c m S) (hA : At k A D nB N c m S cW dT a e (Qk A h) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', (D.rings.length = 0 ∧ At k A D nB N c m S cN dT a e (Qh h) noM g' st') ∨ At k A D nB N c m S cY dT a e (Qy A D h 0) noM g' st') st := by
  have hQ := hA.p.1.q
  have hT := parts_loc (g42 hA)
  have g40 : g 40 = A.rb := hA.p.1.con 40 (by decide) (by decide)
  have g41 : g 41 = BitVec.ofNat 64 D.rings.length := hA.p.1.con 41 (by decide) (by decide)
  have hlt := rings_lt R
  have n41 : Nm (cW.envAt k g st.data) (.var 41) D.rings.length := ⟨g41, hlt⟩
  have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 41) (.var 41)) (.lit 0)).eval (cW.envAt k g st.data) = decide (D.rings.length = 0) := n41.and_self.eq (Nm.lit 0 (by decide))
  refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ hA hT (by simp) wW ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ ⟨_, .inl ⟨of_decide_eq_true (hz.symm.trans hcd.1), goT (T := P0) (T' := P0) (M' := noM) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eWN
      (parts_loc (by have h := g42 hA; exact h)) (by simp) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) hQ.1 trivial⟩⟩
  · have h0 : ¬ D.rings.length = 0 := of_decide_eq_false (hz.symm.trans hcd.1)
    have e40 : ∀ n, BinOp.apply .add .W64 (g 40) (BitVec.ofNat 64 n) = A.rb + BitVec.ofNat 64 n := fun n ↦ by rw [g40, add64]
    have hE : Ent A 0 (gOf σWY (cW.envAt k g st.data)) := fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact (e40 _).trans (by congr 2)
    have h63 : gOf σWY (cW.envAt k g st.data) 63 = A.rb + BitVec.ofNat 64 (176 * 0) := (show gOf σWY (cW.envAt k g st.data) 63 = g 40 from rfl).trans (g40.trans (BitVec.add_zero _).symm)
    have hQ' : Qy A D h 0 (gOf σWY (cW.envAt k g st.data)) := by
      refine ⟨⟨(St.keep (env := cW.envAt k g st.data) (St_of_Qk hQ) (by decide)).app (.cons h63 (.cons ?_ (.cons ?_ .nil))), by omega⟩, hE⟩
      · show BinOp.apply .add .W64 (g 40) (BinOp.apply .mul .W64 (g 41) (BitVec.ofNat 64 176)) = _
        rw [g40, g41, mul64, nmul, add64, Nat.mul_comm]; rfl
      · show BinOp.apply .add .W64 (BitVec.ofNat 64 160) (g 53) = _
        rw [hQ.2.2, add64, BitVec.add_comm]; rfl
    exact .done _ ⟨_, .inr (goT (T := P0) (T' := P0) (M' := noM) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eWY (parts_loc (by have h := g42 hA; exact h))
      (rx_ent R hQ'.1.2 hE) (al_ent h63 (fun x hx ↦ by
        have := bases_ent hE x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact this)) (fun _ hq ↦ by cases hq) hQ' trivial)⟩

/-- **After a ring**: the next one, or the block's end. -/
theorem z_next (R : Rn tr rt k A D nB N c m S) (hA : At k A D nB N c m S cZ dT a e (Qz A D h i) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', (i + 1 = D.rings.length ∧ At k A D nB N c m S cN dT a e (Qh h) noM g' st') ∨ At k A D nB N c m S cY dT a e (Qy A D h (i + 1)) noM g' st') st := by
  obtain ⟨hQ, hi⟩ := hA.p.1.q
  have hT := parts_loc (g42 hA)
  have g63 : g 63 = A.rb + BitVec.ofNat 64 (176 * i) := hQ 63 (by decide)
  have g64 : g 64 = A.rb + BitVec.ofNat 64 (176 * D.rings.length) := hQ 64 (by decide)
  have hlen : 176 * D.rings.length < 2 ^ 64 := R.h.inv.src.2.2.2.2.few
  have e63 : BinOp.apply .add .W64 (BitVec.ofNat 64 176) (g 63) = A.rb + BitVec.ofNat 64 (176 * (i + 1)) := by rw [g63, add64, Nat.mul_succ, ← nadd]; bv_omega
  have hz : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 176) (.var 63)) (.var 64)).eval (cZ.envAt k g st.data) = decide (i + 1 = D.rings.length) := by
    rw [ev_eq]
    show decide (BinOp.apply .add .W64 (BitVec.ofNat 64 176) (g 63) = g 64) = _
    rw [e63, g64]
    exact decide_eq_decide.mpr ⟨fun h ↦ by have := ofNat_inj (by omega) (by omega) ((BitVec.add_right_inj _).mp h); omega, fun h ↦ by rw [h]⟩
  refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ hA hT (by simp) wZ ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · exact .done _ ⟨_, .inl ⟨of_decide_eq_true (hz.symm.trans hcd.1), goT (T := P0) (T' := P0) (M' := noM) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eZN
      (parts_loc (by have h := g42 hA; exact h)) (by simp) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) (Qh_of_St hQ (by decide)) trivial⟩⟩
  · have h0 : ¬ i + 1 = D.rings.length := of_decide_eq_false (hz.symm.trans hcd.1)
    have e : ∀ n, BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 63) (BitVec.ofNat 64 176)) (BitVec.ofNat 64 n) = A.rb + BitVec.ofNat 64 (176 * (i + 1) + n) := fun n ↦ by
      rw [g63, add64, add64, add_ofNat_add, add_ofNat_add]; congr 2; omega
    have hE : Ent A (i + 1) (gOf σZY (cZ.envAt k g st.data)) := fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact e _
    have hQ' : Qy A D h (i + 1) (gOf σZY (cZ.envAt k g st.data)) :=
      ⟨⟨(St.keep (env := cZ.envAt k g st.data) (W_blk (hQ.sub (l' := lB) (by decide))) (by decide)).app (.cons e63 (.cons (hQ 64 (by decide)) (.cons (hQ 134 (by decide)) .nil))), by omega⟩, hE⟩
    exact .done _ ⟨_, .inr (goT (T := P0) (T' := P0) (M' := noM) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eZY (parts_loc (by have h := g42 hA; exact h))
      (rx_ent R hQ'.1.2 hE) (al_ent e63 (fun x hx ↦ by
        have := bases_ent hE x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact this)) (fun _ hq ↦ by cases hq) hQ' trivial)⟩

/-! ## The ring's window -/

omit [Host] in
theorem Ent.keep [Kraken.Labels] {env : Env} (hE : Ent A i env.vars) (hσ : free σ [65, 66, 67, 68, 69] = true) : Ent A i (gOf σ env) := fun x hx ↦
  (gOf_none (Option.isNone_iff_eq_none.mp (List.all_eq_true.mp hσ x.1 (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> decide)))).trans (hE x hx)

omit [Host] in
theorem win_iff {r : RingJ} {n : Nat} (hs : r.Shape n) : ¬ (if 1024 * h < r.off then r.off else 1024 * h) <
    (if ¬ r.off + r.len < 1024 * (h + 1) then 1024 * (h + 1) else r.off + r.len) ↔ ¬ Win r h := by
  obtain ⟨p, hp⟩ := hs.off
  obtain ⟨q, hq⟩ := hs.len
  refine not_congr ⟨fun hlt ↦ ⟨?_, ?_⟩, fun hw ↦ ?_⟩
  · split at hlt <;> split at hlt <;> omega
  · split at hlt <;> split at hlt <;> omega
  · have h1 := hw.lo
    have h2 := hw.hi
    split <;> split <;> omega

/-- **A ring's window holds the block**, or the ring is done. -/
theorem y_next (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hA : At k A D nB N c m S cY dT a e (Qy A D h i) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', (¬ Win (rg D i) h ∧ At k A D nB N c m S cZ dT a e (Qz A D h i) noM g' st') ∨ At k A D nB N c m S cB dT a e (Qb A D h i) noM g' st') st := by
  have hQ := hA.p.1.q
  obtain ⟨⟨hq, hi⟩, hE⟩ := hQ
  have hT := parts_loc (g42 hA)
  obtain ⟨a1, -, -, a4⟩ := nums R.h hh
  have hs := ring_shape R.h.inv.src hi
  have hf := hs.fits
  have n50 : Nm (cY.envAt k g st.data) (.var 50) h := ⟨hq 50 (by decide), by omega⟩
  obtain ⟨⟨o1, o2⟩, o3, o4⟩ := ring_word (A := A) (env := cY.envAt k g st.data) (r := 17) hA.p.1.inv.src hi
    (show (_, [(rg D i).off, (rg D i).len]) ∈ _ from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))))) (hE (69, 160) (by simp))
  have l0 : Nm (cY.envAt k g st.data) (.load 17 0 8) (rg D i).off := ⟨o1, o2⟩
  have l1 : Nm (cY.envAt k g st.data) (.load 17 8 8) (rg D i).len := ⟨o3, o4⟩
  have m0 := (Nm.lit 1024 (by decide)).mul n50 (by omega)
  have m1 := (Nm.lit 1024 (by decide)).mul (n50.add (Nm.lit 1 (by decide)) (by omega)) (by omega)
  have l2 := l0.add l1 (by omega)
  have hz := ev_not ((Nm.ite (l0.gt m0) l0 m0).ult (Nm.ite (ev_not (l2.ult m1)) m1 l2))
  refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ hA hT (rx_ent R hi hE) wY ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have hw := (win_iff hs).mp (of_decide_eq_true (hz.symm.trans hcd.1))
    exact .done _ ⟨_, .inl ⟨hw, goT (T := P0) (T' := P0) (M' := noM) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eYZ
      (parts_loc (by have h := g42 hA; exact h)) (by simp) (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) ⟨hq, hi⟩ trivial⟩⟩
  · have hw : Win (rg D i) h := Classical.byContradiction fun hn ↦ of_decide_eq_false (hz.symm.trans hcd.1) ((win_iff hs).mpr hn)
    obtain ⟨w1, w2⟩ := hw
    have hE' : Ent A i (gOf σYB (cY.envAt k g st.data)) := hE.keep (env := cY.envAt k g st.data) (by decide)
    have hQ' : Qb A D h i (gOf σYB (cY.envAt k g st.data)) := by
      refine ⟨⟨⟨hq.keep (env := cY.envAt k g st.data) (by decide), hi⟩, hE'⟩, ⟨w1, w2⟩, o1, ?_, ?_⟩
      · exact (Nm.ite (l0.gt m0) l0 m0).1.trans (by rw [ite_eq_right (by omega)])
      · exact (Nm.ite (ev_not (l2.ult m1)) m1 l2).1.trans (by rw [ite_eq_left (by omega)])
    exact .done _ ⟨_, .inr (goT (T := P0) (T' := P0) (M' := noM) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eYB (parts_loc (by have h := g42 hA; exact h))
      (rx_ent R hi hE') (al_ent (hQ'.1.1.1 63 (by decide)) (fun x hx ↦ by
        have := bases_ent hE' x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> exact this)) (fun _ hq ↦ by cases hq) hQ' trivial)⟩

/-- **The ring's numbers**, before its first segment. -/
theorem b_s (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hA : At k A D nB N c m S cB dT a e (Qb A D h i) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S cS dT a e (Qs A D h i 0 0 lD) noM g' st') st := by
  obtain ⟨⟨⟨hq, hi⟩, hE⟩, hw, h76, h78, h79⟩ := hA.p.1.q
  have hT := parts_loc (g42 hA)
  obtain ⟨a1, -, -, a4⟩ := nums R.h hh
  have hs := ring_shape R.h.inv.src hi
  have hf := hs.fits
  have ht := hs.tile
  obtain ⟨w1, w2⟩ := hw
  have hsrc := hA.p.1.inv.src
  obtain ⟨⟨p1, p1'⟩, p2, p2'⟩ := ring_word (A := A) (env := cB.envAt k g st.data) (r := 13) hsrc hi (show (_, [(A.lp i).toNat, (rg D i).lo.length]) ∈ _ from List.mem_cons_self ..) (hE (65, 8) (by simp))
  obtain ⟨⟨q1, q1'⟩, q2, q2'⟩ := ring_word (A := A) (env := cB.envAt k g st.data) (r := 14) hsrc hi
    (show (_, [(A.hp i).toNat, (rg D i).hi.length]) ∈ _ from List.mem_cons_of_mem _ (List.mem_cons_self ..)) (hE (66, 32) (by simp))
  obtain ⟨⟨t1, t1'⟩, t2, t2'⟩ := ring_word (A := A) (env := cB.envAt k g st.data) (r := 15) hsrc hi
    (show (_, [(A.t0 i).toNat, 16]) ∈ _ from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))) (hE (67, 56) (by simp))
  obtain ⟨⟨u1, u1'⟩, u2, u2'⟩ := ring_word (A := A) (env := cB.envAt k g st.data) (r := 16) hsrc hi
    (show (_, [(A.t1 i).toNat, 8]) ∈ _ from List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)))) (hE (68, 112) (by simp))
  rw [ofNat_toNat] at p1 q1 t1 u1
  have n50 : Nm (cB.envAt k g st.data) (.var 50) h := ⟨hq 50 (by decide), by omega⟩
  have n43 : Nm (cB.envAt k g st.data) (.var 43) 1024 := ⟨hq 43 (by decide), by decide⟩
  have n76 : Nm (cB.envAt k g st.data) (.var 76) (rg D i).off := ⟨h76, by omega⟩
  have n78 : Nm (cB.envAt k g st.data) (.var 78) (1024 * h) := ⟨h78, by omega⟩
  have n79 : Nm (cB.envAt k g st.data) (.var 79) (1024 * (h + 1)) := ⟨h79, by omega⟩
  have m0 := (Nm.lit 1024 (by decide)).mul n50 (by omega)
  have s1 := (n79.sub m0 (by omega)).of (y := 1024) (by omega)
  have s2 := (n78.sub m0 (Nat.le_refl _)).of (y := 0) (by omega)
  have s3 := (s1.sub s2 (Nat.zero_le _)).of (y := 1024) (by omega)
  have s4 : Nm (cB.envAt k g st.data) (.bin .sub .W64 (.var 78) (.var 76)) (winX (rg D i) h) := n78.sub n76 w1
  have hx : winX (rg D i) h + 1024 ≤ (rg D i).len := by unfold winX; omega
  have s5 := s3.add s4 (by omega)
  have nl : Nm (cB.envAt k g st.data) (.load 13 8 8) (rg D i).lo.length := ⟨p2, p2'⟩
  have nh : Nm (cB.envAt k g st.data) (.load 14 8 8) (rg D i).hi.length := ⟨q2, q2'⟩
  have nm := (nh.mul nl (by rw [Nat.mul_comm, ht]; omega)).of (y := (rg D i).len) (by rw [Nat.mul_comm, ht])
  have c1 := s1.ult s2
  have c2 := s1.gt n43
  have c3 := s5.gt nm
  have c4 := nl.and_self.eq (Nm.lit 0 (by decide))
  refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ hA hT (rx_ent R hi hE) wB ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨_, hcd, _⟩ ↦ absurd (of_decide_eq_true (c1.symm.trans hcd.1)) (by omega), fun st' ⟨_, hcd, _⟩ ↦ absurd (of_decide_eq_true (c2.symm.trans hcd.1)) (by omega),
      fun st' ⟨_, hcd, _⟩ ↦ absurd (of_decide_eq_true (c3.symm.trans hcd.1)) (by omega), fun st' ⟨_, hcd, _⟩ ↦ absurd (of_decide_eq_true (c4.symm.trans hcd.1)) (Nat.ne_of_gt hs.lo0),
      fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have eW : St lD (W A D h i 0 0) (gOf σBS (cB.envAt k g st.data)) := by
    refine St.app (l := lW) (l' := [84]) (St.app (l := lR) (l' := [70, 71, 72, 73, 74, 75, 80, 81, 82, 83, 132, 133]) (hq.keep (env := cB.envAt k g st.data) (by decide)) (.cons p1 (.cons p2 (.cons q1 (.cons q2 (.cons t1 (.cons u1 (.cons s4.1 (.cons ?_ (.cons ?_ (.cons s3.1
      (.cons t2 (.cons u2 .nil))))))))))))) (.cons rfl .nil)
    · show BinOp.apply .add .W64 (g 53) ((mul (x3 (.bin .sub .W64 (.var 78) (.bin .mul .W64 (.lit 1024) (.var 50)))) 8).eval (cB.envAt k g st.data)) = _
      rw [mul_eval (x3_eval s2.1), show g 53 = _ from hq 53 (by decide), add64]
      exact BitVec.add_zero _
    · have e1 : (Sym.bin .mul .W64 (.lit 1024) (.var 52)).eval (cB.envAt k g st.data) = 0#64 - BitVec.ofNat 64 (1024 * (24 * h)) := by
        show BinOp.apply .mul .W64 (BitVec.ofNat 64 1024) (g 52) = _
        rw [show g 52 = _ from hq 52 (by decide), mul64]
        show BitVec.ofNat 64 1024 * (0#64 - BitVec.ofNat 64 (24 * h)) = _
        rw [BitVec.zero_sub, BitVec.mul_neg, nmul, BitVec.zero_sub]
      have e2 := (Nm.ite (n76.gt m0) n76 m0).of (y := 1024 * h) (by rw [ite_eq_right (by omega)])
      show BinOp.apply .add .W64 (g 134) (BinOp.apply .add .W64 ((Sym.bin .mul .W64 (.lit 1024) (.var 52)).eval (cB.envAt k g st.data)) ((mul (x3 _) 8).eval (cB.envAt k g st.data))) = _
      rw [mul_eval (x3_eval e2.1), e1, show g 134 = _ from hq 134 (by decide), add64, add64, show 3 * (1024 * h) * 8 = 1024 * (24 * h) by omega]
      show _ + (0#64 - _ + _) = _
      rw [BitVec.sub_add_cancel]; exact BitVec.add_zero _
  exact .done _ ⟨_, goT (T := P0) (T' := P0) (M' := noM) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eBS (parts_loc (by have h := g42 hA; exact h)) (by simp)
    (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) ⟨eW, hi, ⟨w1, w2⟩, Nat.dvd_zero _, by decide⟩ trivial⟩

end

end ProverX64V3Clmul.Whir.BasisTerms
