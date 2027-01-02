module

public import ProverX64V3Clmul.Whir.FillStrips.Windows
public import ProverX64V3Clmul.Whir.RunReplica.Sizes

/-!
# The sparse transform's first pass: the nonzeros of a window

- `cntB`: the nonzeros before a position, and `lt_cntB`: which these are. `Srch`: what the binary search knows; `Srch.step`, `Srch.last`: a turn, and its end.
- `posAt`: a nonzero's position in memory. `search`: one of the two searches.
- `toC`: **from the test of an occupied window to the cut `cC`**, where the numbers of the first nonzero and of the first one after the window are known.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.FnWalk
open ProverX64V3Clmul.Whir.ChunkWalk (noH toNat_ofNat_of toNat_off ev_eq ev_ult and64 add64 sub64 shl64 shr64 ofNat_inj load_word)
open ProverX64V3Clmul.Whir.RunReplica (noOwn sCut reg_sub shrS_eval)
open ProverAsm.Model.Whir.Induce (partitionPoint)
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

/-- The position of nonzero `i`. -/
def pos (D : FillData) (i : Nat) : Nat := (D.nz.getD i (0, 0)).1
/-- The number of nonzeros before the position `t`. -/
def cntB (D : FillData) (t : Nat) : Nat := partitionPoint D.nz fun pv ↦ decide (pv.1 < t)

/-- **What the search for `t` knows**: the answer lies in the `sz` places after `bs`, which is before it. -/
structure Srch (D : FillData) (t bs sz : Nat) : Prop where
  one : 1 ≤ sz
  len : bs + sz ≤ D.nz.length
  le : cntB D t ≤ bs + sz
  ge : bs = 0 ∨ bs < cntB D t

/-- **The window's nonzeros are known.** -/
structure Own (D : FillData) (c : Claim) (b1 : BitVec 64 × Nat) (w : Nat) (g : Nat → BitVec 64) : Prop extends Win c b1 w g where
  g56 : g 56 = BitVec.ofNat 64 c.stop
  g64 : g 64 = BitVec.ofNat 64 (D.first w)
  g65 : g 65 = BitVec.ofNat 64 (D.first (w + 1))

end

public section

variable {A : FillAt} {D : FillData} {c : Claim} {m : MachineData} {S : Nat} {b : Bool} {bs : List (BitVec 64 × Nat)} {d : DataMem} {b1 : BitVec 64 × Nat} {w t : Nat}
  {g : Nat → BitVec 64}

theorem takeWhile_lt : ∀ (l : List (Nat × E)), l.Pairwise (fun a b ↦ a.1 ≤ b.1) → ∀ i, i < (l.takeWhile fun pv ↦ decide (pv.1 < t)).length ↔ i < l.length ∧ (l.getD i (0, 0)).1 < t
  | [], _, i => by simp
  | a :: l, h, i => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 h
    by_cases ha : a.1 < t
    · rw [List.takeWhile_cons_of_pos (by simpa using ha)]
      cases i with
      | zero => simp [ha]
      | succ i => simpa using takeWhile_lt l h2 i
    · rw [List.takeWhile_cons_of_neg (by simpa using ha)]
      refine ⟨fun h ↦ absurd h (Nat.not_lt_zero _), fun ⟨h3, h4⟩ ↦ absurd h4 ?_⟩
      cases i with
      | zero => simpa using ha
      | succ i =>
        have hi : i < l.length := by simpa using h3
        have := h1 _ (List.getElem_mem hi)
        rw [List.getD_cons_succ, List.getD_eq_getElem _ _ hi]; omega

/-- **The nonzeros before a position** are the first ones. -/
theorem lt_cntB (f : D.Fit) (t i : Nat) : i < cntB D t ↔ i < D.nz.length ∧ pos D i < t := takeWhile_lt _ f.sorted i

theorem Srch.start (h : 0 < D.nz.length) (f : D.Fit) (t : Nat) : Srch D t 0 D.nz.length :=
  ⟨h, by omega, by rw [Nat.zero_add]; exact Nat.le_of_not_lt fun h1 ↦ absurd ((lt_cntB f t _).1 h1).1 (Nat.lt_irrefl _), .inl rfl⟩

theorem Srch.step {bs sz : Nat} (h : Srch D t bs sz) (f : D.Fit) (h2 : 2 ≤ sz) :
    Srch D t (if pos D (bs + sz / 2) < t then bs + sz / 2 else bs) (sz - sz / 2) := by
  have h1 := h.len
  have h3 := h.le
  have hm := lt_cntB f t (bs + sz / 2)
  by_cases hp : pos D (bs + sz / 2) < t
  · rw [ite_eq_left hp]
    exact ⟨by omega, by omega, by omega, .inr (hm.2 ⟨by omega, hp⟩)⟩
  · rw [ite_eq_right hp]
    exact ⟨by omega, by omega, Nat.le_of_not_lt fun h4 ↦ hp (hm.1 (by omega)).2, h.ge⟩

theorem Srch.last {bs : Nat} (h : Srch D t bs 1) (f : D.Fit) : cntB D t = bs + if pos D bs < t then 1 else 0 := by
  have h1 := h.len
  have h3 := h.le
  have hm := lt_cntB f t bs
  by_cases hp : pos D bs < t
  · rw [ite_eq_left hp]; have := hm.2 ⟨by omega, hp⟩; omega
  · rw [ite_eq_right hp]
    have : ¬ bs < cntB D t := fun h4 ↦ hp (hm.1 h4).2
    have := h.ge; omega

/-- The nonzeros are few. -/
theorem Clm.nzlt [Kraken.Labels] (h : Clm A D c m S) : D.nz.length ≤ 2 ^ 59 := by
  have := h.inv.place.nz; unfold NoWrap at this; omega

/-- An occupied window has a nonzero. -/
theorem nz_pos (f : D.Fit) (hw : w < D.wins) (ho : D.occ.getD w false = true) : 0 < D.nz.length := by
  obtain ⟨pv, h1, -⟩ := (f.iff w hw).1 ho
  exact List.length_pos_of_mem h1

theorem nz32 (pv : Nat × E) : (wordBytes pv.1.toUInt64 ++ pv.2.toBytes).length = 32 := by rw [List.length_append, ChunkWalk.length_wordBytes, ChunkWalk.length_eBytes]

theorem nzBytes_length (D : FillData) : (nzBytes D).length = 32 * D.nz.length := by
  unfold nzBytes
  generalize D.nz = l
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.flatMap_cons, List.length_append, ih, nz32, List.length_cons]; omega

/-- **A nonzero's position in memory.** -/
theorem posAt [Kraken.Labels] (h : Clm A D c m S) {i : Nat} (hi : i < D.nz.length) {d : DataMem} (hd : ∀ q, Fixs A D q → d.get? q = m.dmem.get? q) :
    Reg (Fixs A D) (A.nzB + BitVec.ofNat 64 (32 * i)) 8 ∧ WordAt d (A.nzB + BitVec.ofNat 64 (32 * i)) 8 (pos D i) ∧ pos D i < 2 ^ 27 := by
  have f := h.inv.fit
  have hN := h.inv.place.nz
  have hr : Reg (Fixs A D) (A.nzB + BitVec.ofNat 64 (32 * i)) 8 :=
    reg_sub hN (by omega) (by decide) fun q hq ↦ .inl (.inr (.inr (.inr (.inr (.inr (.inl hq))))))
  have hp : pos D i < 2 ^ 27 := by
    unfold pos
    rw [List.getD_eq_getElem _ _ hi]
    exact Nat.lt_of_lt_of_le (f.lt _ (List.getElem_mem hi)) (Nat.pow_le_pow_right (by decide) f.dim)
  refine ⟨hr, ?_, hp⟩
  have hw : WordAt d (A.nzB + BitVec.ofNat 64 (32 * i)) 8 (pos D i).toUInt64.toNat := by
    refine ChunkWalk.wordAt_of_bytes (v := (pos D i).toUInt64.toBitVec) fun o ho ↦ ?_
    have h1 : (nzBytes D).getD (32 * i + o) 0 = byteOf (pos D i).toUInt64.toBitVec o := by
      unfold nzBytes
      rw [ChunkWalk.flatMap_eq_range D.nz (0, 0), ChunkWalk.flat_get (fun i ↦ wordBytes (D.nz.getD i (0, 0)).1.toUInt64 ++ (D.nz.getD i (0, 0)).2.toBytes) 32 (fun i ↦ nz32 _) _ i hi o (by omega),
        List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [ChunkWalk.length_wordBytes]; exact ho), ← ChunkWalk.wordBytes_get _ ho, List.getD_eq_getElem?_getD]; rfl
    have hl1 : 32 * i + o < (nzBytes D).length := by rw [nzBytes_length]; omega
    rw [hd _ (hr.2.2 o ho), add_ofNat_add, h.inv.src.nz _ hl1, ← h1, List.getD_eq_getElem _ _ hl1]
  rwa [show (pos D i).toUInt64.toNat = pos D i from Nat.mod_eq_of_lt (by omega)] at hw

section
variable [Host] {rt : Runtime} {ids : Prop} {tb : BitVec 64} {k : Nat} {st : MachineState} {env : Env}

/-- The place of a nonzero. -/
theorem nz_eval {s : Sym} {i : Nat} (h40 : env.vars 40 = A.nzB) (hs : s.eval env = BitVec.ofNat 64 i) (hi : i < 2 ^ 59) : (nzS s).eval env = A.nzB + BitVec.ofNat 64 (32 * i) := by
  show BinOp.apply .add .W64 (env.vars 40) (BinOp.apply .shl .W64 (s.eval env) (BitVec.ofNat 64 5)) = _
  rw [add64, shl64 _ (by decide), h40, hs]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega), Nat.shiftLeft_eq]; omega

theorem add_eval {s s' : Sym} {x y : Nat} (h : s.eval env = BitVec.ofNat 64 x) (h' : s'.eval env = BitVec.ofNat 64 y) : (addS s s').eval env = BitVec.ofNat 64 (x + y) := by
  show BinOp.apply .add .W64 _ _ = _
  rw [add64, h, h', BitVec.ofNat_add]

theorem sub_eval {s s' : Sym} {x y : Nat} (h : s.eval env = BitVec.ofNat 64 x) (h' : s'.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y ≤ x) :
    (subS s s').eval env = BitVec.ofNat 64 (x - y) := by
  show BinOp.apply .sub .W64 _ _ = _
  rw [sub64, h, h']
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_of hx, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]; omega

theorem gt_eval {s s' : Sym} {x y : Nat} (h : s.eval env = BitVec.ofNat 64 x) (h' : s'.eval env = BitVec.ofNat 64 y) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (gtS s s').eval env = decide (y < x) := by
  show ((!(ltS s s').eval env) && !(eqS s s').eval env) = _
  rw [ev_ult, ev_eq, h, h', toNat_ofNat_of hx, toNat_ofNat_of hy]
  by_cases h1 : x = y
  · subst h1; simp
  · have h2 : ¬ BitVec.ofNat 64 x = BitVec.ofNat 64 y := fun e ↦ h1 (ofNat_inj hx hy e)
    by_cases h3 : x < y
    · simp [h2, h3, show ¬ y < x by omega]
    · simp [h2, h3, show y < x by omega]

theorem half_eval {s : Sym} {x : Nat} (h : s.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 64) : (shrS s 1).eval env = BitVec.ofNat 64 (x / 2) :=
  (shrS_eval h hx (by decide)).trans (by rw [Nat.pow_one])

/-- The next base of the search. -/
theorem pick_eval {s : Sym} {bs sz p : Nat} (hl : ld0.eval env = BitVec.ofNat 64 p) (hs : s.eval env = BitVec.ofNat 64 t) (hp : p < 2 ^ 64) (ht : t < 2 ^ 64)
    (h61 : env.vars 61 = BitVec.ofNat 64 sz) (h62 : env.vars 62 = BitVec.ofNat 64 bs) (hz : sz < 2 ^ 64) :
    (pickS s).eval env = BitVec.ofNat 64 (if p < t then bs + sz / 2 else bs) := by
  show (if (!(ltS ld0 s).eval env) = true then env.vars 62 else midS.eval env) = _
  have hm : midS.eval env = BitVec.ofNat 64 (sz / 2 + bs) := add_eval (s := shrS (.var 61) 1) (half_eval h61 hz) h62
  rw [ev_ult, hl, hs, toNat_ofNat_of hp, toNat_ofNat_of ht, hm]
  by_cases h : p < t
  · rw [ite_eq_right (by simpa using h), ite_eq_left h, Nat.add_comm]
  · rw [ite_eq_left (by simpa using h), ite_eq_right h, h62]

/-- **A search**: the loop's cut `X`, its end's cut `Y`, the position `t`, which is the value of `tS`. `Q` is what else the ghosts say. -/
theorem search {X Y : Cut2} {tS : Sym} {Q : (Nat → BitVec 64) → Prop} (hp : Placed code k) (h : Clm A D c m S) (hs : Sg (Fixs A D) (fillW A D c) m S [b1] d) (hwc : w ≤ c.stop)
    (kX : Chk X [] [.to (L (pd b)) X X [(57, nzS (addS (shrS leftS 1) (pickS tS))), (61, leftS), (62, pickS tS)] [(moreB, true)],
      .to (L (pd b)) X Y [(57, nzS (pickS tS)), (62, pickS tS)] [(moreB, false)]])
    (sX : Shape (L (pd b)) [(57, 8)] [] X) (sY : Shape (L (pd b)) [(57, 8)] [] Y) (aX : X.aliases = [(nzS midS, 22, 0)]) (aY : Y.aliases = [(nzS (.var 62), 22, 0)])
    (bX : X.bounds = []) (bY : Y.bounds = []) (ht : t < 2 ^ 64) (hQ : ∀ g g' : Nat → BitVec 64, (∀ j, j ≠ 57 → j ≠ 61 → j ≠ 62 → g' j = g j) → Q g → Q g')
    (eT : ∀ env : Env, Q env.vars → tS.eval env = BitVec.ofNat 64 t) :
    ∀ sz bs g st, 2 ≤ sz → Srch D t bs sz → AT A D c m S k b [b1] d X (fun g d ↦ (Q g ∧ g 61 = BitVec.ofNat 64 sz ∧ g 62 = BitVec.ofNat 64 bs ∧
      g 57 = A.nzB + BitVec.ofNat 64 (32 * (bs + sz / 2))) ∧ Kd A D c w d) g st →
      Eventually (TrS rt (RS A D c ids tb) (fillW A D c) m S [b1]) (fun st ↦ ∃ g bs, Srch D t bs 1 ∧ AT A D c m S k b [b1] d Y
        (fun g d ↦ (Q g ∧ g 62 = BitVec.ofNat 64 bs ∧ g 57 = A.nzB + BitVec.ofNat 64 (32 * bs)) ∧ Kd A D c w d) g st) st := by
  have hcl := h.cl (ids := ids) (tb := tb) b
  have C := hcl.ctx (rt := rt) hs hp
  have f := h.inv.fit
  have hn := h.nzlt
  intro sz
  induction sz using Nat.strong_induction_on with
  | _ sz ih =>
  intro bs g st h2 hB hA
  obtain ⟨⟨q0, q61, q62, q57⟩, hK⟩ := hA.p.p
  have hlen := hB.len
  have h40 : g 40 = A.nzB := hA.p.con 40 (by decide) (show 40 < 50 by decide)
  obtain ⟨p1, p2, p3⟩ := posAt h (i := bs + sz / 2) (by omega) fun q hq ↦ fixAt hs hA hq
  let env := X.envAt k g st.data
  have e22 : env.base 22 = g 57 := Env.base_eq (env := env) (b := g 57) (n := 8) (by show (X.regions g)[22]? = _; rw [Cut.regions_get, sX.rs]; rfl)
  have el : ld0.eval env = BitVec.ofNat 64 (pos D (bs + sz / 2)) :=
    load_word (env := env) (b := A.nzB + BitVec.ofNat 64 (32 * (bs + sz / 2))) (by rw [e22, q57]; exact BitVec.add_zero _) (by rw [toNat_ofNat_of (by omega)]; exact p2)
  have e1 : halfS.eval env = BitVec.ofNat 64 (sz / 2) := half_eval (s := v 61) q61 (by omega)
  have e2 : leftS.eval env = BitVec.ofNat 64 (sz - sz / 2) := sub_eval q61 e1 (by omega) (by omega)
  have e3 : (pickS tS).eval env = BitVec.ofNat 64 (if pos D (bs + sz / 2) < t then bs + sz / 2 else bs) := pick_eval el (eT env q0) (by omega) ht q61 q62 (by omega)
  have e4 : moreB.eval env = decide (1 < sz - sz / 2) := gt_eval e2 rfl (by omega) (by decide)
  have hst := hB.step f h2
  generalize hbs : (if pos D (bs + sz / 2) < t then bs + sz / 2 else bs) = bs' at e3 hst
  have hl' := hst.len
  have keep : ∀ {σ : List (Nat × Sym)}, (∀ j, j ≠ 57 → j ≠ 61 → j ≠ 62 → σ.lookup j = none) → Q (gOf σ env) := fun hσ ↦ hQ g _ (fun j a b c ↦ ChunkWalk.gOf_none (hσ j a b c)) q0
  refine C.go sX hA (rx1 (by rw [q57]; exact p1)) noOwn kX no_dead (fun e he ↦ ?_) fun e he hcs SS st1 hm hck hpc ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl <;> trivial
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · have hm1 : 1 < sz - sz / 2 := by simpa using e4.symm.trans (hcs (moreB, true) (by simp [Ed.to]))
    have e5 : (shrS leftS 1).eval env = BitVec.ofNat 64 ((sz - sz / 2) / 2) := half_eval e2 (by omega)
    have e6 : (nzS (addS (shrS leftS 1) (pickS tS))).eval env = A.nzB + BitVec.ofNat 64 (32 * (bs' + (sz - sz / 2) / 2)) :=
      (nz_eval h40 (add_eval e5 e3) (by omega)).trans (by rw [Nat.add_comm bs'])
    refine Exists.elim (C.to (own := []) (rx := [(57, 8)]) (P' := fun g d ↦ (Q g ∧ g 61 = BitVec.ofNat 64 (sz - sz / 2) ∧ g 62 = BitVec.ofNat 64 bs' ∧
        g 57 = A.nzB + BitVec.ofNat 64 (32 * (bs' + (sz - sz / 2) / 2))) ∧ Kd A D c w d) hA sX noOwn sX hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp)
      (rx1 (g := gOf _ _) (by
        show Reg (Fixs A D) ((nzS (addS (shrS leftS 1) (pickS tS))).eval env) 8
        rw [e6]; exact (posAt h (by omega) fun q hq ↦ fixAt hs hA hq).1)) noOwn (fun q hq ↦ ?_) (fun _ hq ↦ by rw [bX] at hq; cases hq) fun q ↦
      ⟨⟨keep fun j a b c ↦ by simp [List.lookup, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr b, beq_eq_false_iff_ne.mpr c], e2, e3, e6⟩,
        hK.of h hwc fun q' hq' ↦ hs.keep0 hcl q q' (.inl hq')⟩) fun g1 h1 ↦ ?_
    · rw [aX, List.mem_singleton] at hq
      subst hq
      have h7 : Env.base (X.envAt k (gOf [(57, nzS (addS (shrS leftS 1) (pickS tS))), (61, leftS), (62, pickS tS)] env) st1.data) 22 = (nzS (addS (shrS leftS 1) (pickS tS))).eval env :=
        Env.base_eq (n := 8) (by show (X.regions _)[22]? = _; rw [Cut.regions_get, sX.rs]; rfl)
      refine Eq.trans ?_ ((congrArg (· + BitVec.ofInt 64 0) h7).trans (BitVec.add_zero _)).symm
      rw [e6]
      exact (nz_eval (env := X.envAt k (gOf [(57, nzS (addS (shrS leftS 1) (pickS tS))), (61, leftS), (62, pickS tS)] env) st1.data) h40
        (add_eval (s := shrS (.var 61) 1) (s' := .var 62) (y := bs') (half_eval (s := .var 61) e2 (by omega)) e3) (by omega)).trans (by rw [Nat.add_comm bs'])
    · exact ih _ (by omega) bs' g1 st1 (by omega) hst h1
  · have hm1 : ¬ 1 < sz - sz / 2 := by simpa using e4.symm.trans (hcs (moreB, false) (by simp [Ed.to]))
    rw [show sz - sz / 2 = 1 by omega] at hst
    have e6 : (nzS (pickS tS)).eval env = A.nzB + BitVec.ofNat 64 (32 * bs') := nz_eval h40 e3 (by omega)
    refine Exists.elim (C.to (own := []) (rx := [(57, 8)]) (P' := fun g d ↦ (Q g ∧ g 62 = BitVec.ofNat 64 bs' ∧ g 57 = A.nzB + BitVec.ofNat 64 (32 * bs')) ∧ Kd A D c w d)
      hA sX noOwn sY hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp)
      (rx1 (g := gOf _ _) (by
        show Reg (Fixs A D) ((nzS (pickS tS)).eval env) 8
        rw [e6]; exact (posAt h (by omega) fun q hq ↦ fixAt hs hA hq).1)) noOwn (fun q hq ↦ ?_) (fun _ hq ↦ by rw [bY] at hq; cases hq) fun q ↦
      ⟨⟨keep fun j a b c ↦ by simp [List.lookup, beq_eq_false_iff_ne.mpr a, beq_eq_false_iff_ne.mpr c], e3, e6⟩, hK.of h hwc fun q' hq' ↦ hs.keep0 hcl q q' (.inl hq')⟩) fun g1 h1 ↦ ?_
    · rw [aY, List.mem_singleton] at hq
      subst hq
      have h7 : Env.base (Y.envAt k (gOf [(57, nzS (pickS tS)), (62, pickS tS)] env) st1.data) 22 = (nzS (pickS tS)).eval env :=
        Env.base_eq (n := 8) (by show (Y.regions _)[22]? = _; rw [Cut.regions_get, sY.rs]; rfl)
      refine Eq.trans ?_ ((congrArg (· + BitVec.ofInt 64 0) h7).trans (BitVec.add_zero _)).symm
      rw [e6]
      exact nz_eval (env := Y.envAt k (gOf [(57, nzS (pickS tS)), (62, pickS tS)] env) st1.data) h40 (s := .var 62) e3 (by omega)
    · exact .done _ ⟨g1, bs', hst, h1⟩

/-- The place of the first nonzero that a search reads, of `n`. -/
theorem mid0 {n : Nat} (h40 : env.vars 40 = A.nzB) (h61 : env.vars 61 = BitVec.ofNat 64 n) (h62 : env.vars 62 = BitVec.ofNat 64 0) (hn : n ≤ 2 ^ 59) :
    (nzS midS).eval env = A.nzB + BitVec.ofNat 64 (32 * (0 + n / 2)) := by
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · exact nz_eval h40 (add_eval (s := shrS (.var 61) 1) (s' := .var 62) (half_eval (s := .var 61) h61 (by decide)) h62) (by decide)
  · exact (nz_eval h40 (add_eval (s := shrS (.var 61) 1) (s' := .var 62) (half_eval (s := .var 61) h61 (by omega)) h62) (by omega)).trans (by rw [Nat.add_comm 0])

/-- A window's ghosts as its nonzeros are searched. -/
@[expose] def Pre (c : Claim) (b1 : BitVec 64 × Nat) (w : Nat) (g : Nat → BitVec 64) : Prop := Win c b1 w g ∧ g 56 = BitVec.ofNat 64 c.stop

omit [Host] in
theorem Pre.of {g g' : Nat → BitVec 64} (h : Pre c b1 w g) (e : ∀ i < 57, g' i = g i) : Pre c b1 w g' := ⟨h.1.of fun i hi ↦ e i (by omega), (e 56 (by decide)).trans h.2⟩

/-- The positions of the window's start and end. -/
theorem at_eval (h : env.vars 53 = BitVec.ofNat 64 w) (hw : w < 2 ^ 17) : atS.eval env = BitVec.ofNat 64 (w <<< 10) ∧ toS.eval env = BitVec.ofNat 64 ((w + 1) <<< 10) := by
  have e : ∀ x < 2 ^ 18, BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 10) = BitVec.ofNat 64 (x <<< 10) := fun x hx ↦ by
    rw [shl64 _ (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, toNat_ofNat_of (by omega), toNat_ofNat_of (by rw [Nat.shiftLeft_eq]; omega)]
    rw [Nat.shiftLeft_eq]; omega
  refine ⟨?_, ?_⟩
  · show BinOp.apply .shl .W64 (env.vars 53) _ = _
    rw [h]; exact e w (by omega)
  · show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 1) (env.vars 53)) _ = _
    rw [h, add64, ← BitVec.ofNat_add, Nat.add_comm]; exact e _ (by omega)

theorem bit_eval {s : Sym} {p : Nat} (hl : ld0.eval env = BitVec.ofNat 64 p) (hs : s.eval env = BitVec.ofNat 64 t) (hp : p < 2 ^ 64) (ht : t < 2 ^ 64) :
    (bit (ltS ld0 s)).eval env = BitVec.ofNat 64 (if p < t then 1 else 0) := by
  show (if (ltS ld0 s).eval env = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) = _
  rw [ev_ult, hl, hs, toNat_ofNat_of hp, toNat_ofNat_of ht]
  by_cases h : p < t <;> simp [h]

/-- **The nonzeros of an occupied window**: from its test to their two numbers. -/
theorem toC (hp : Placed code k) (h : Clm A D c m S) (hs : Sg (Fixs A D) (fillW A D c) m S [b1] d) (hwc : w < c.stop) (ho : D.occ.getD w false = true)
    (hA : SAt A D c m S k b b1 w d st) :
    Eventually (TrS rt (RS A D c ids tb) (fillW A D c) m S [b1]) (fun st ↦ ∃ g, AT A D c m S k b [b1] d (cC (pd b)) (fun g d ↦ Own D c b1 w g ∧ Kd A D c w d) g st) st := by
  have hcl := h.cl (ids := ids) (tb := tb) b
  have C := hcl.ctx (rt := rt) hs hp
  have f := h.inv.fit
  have hn := h.nzlt
  have hwW : w < D.wins := by have := h.le; omega
  have hw17 : w < 2 ^ 17 := Nat.lt_of_lt_of_le hwW (sizes f).1
  have hn0 := nz_pos f hwW ho
  have t1 : w <<< 10 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  have t2 : (w + 1) <<< 10 < 2 ^ 64 := by rw [Nat.shiftLeft_eq]; omega
  have rest : ∀ {st : MachineState} {d' : DataMem} {env : Env}, Kd A D c w st.data.dmem → (∀ q, ¬ scratch m S q → ¬ InLim env [] q → d'.get? q = st.data.dmem.get? q) → Kd A D c w d' :=
    fun hK q ↦ hK.of h (by omega) fun q' hq' ↦ hs.keep0 hcl q q' (.inl hq')
  -- the loads of a cut whose region is a nonzero
  have load : ∀ {X : Cut2} {g : Nat → BitVec 64} {st : MachineState} {P : (Nat → BitVec 64) → DataMem → Prop} {i : Nat}, AT A D c m S k b [b1] d X P g st →
      Shape (L (pd b)) [(57, 8)] [] X → g 57 = A.nzB + BitVec.ofNat 64 (32 * i) → i < D.nz.length → ld0.eval (X.envAt k g st.data) = BitVec.ofNat 64 (pos D i) :=
    fun {X g st P i} hA sX q57 hi ↦ by
      have e22 : (X.envAt k g st.data).base 22 = g 57 :=
        Env.base_eq (env := X.envAt k g st.data) (b := g 57) (n := 8) (by show (X.regions g)[22]? = _; rw [Cut.regions_get, sX.rs]; rfl)
      obtain ⟨-, p2, p3⟩ := posAt h hi fun q hq ↦ fixAt hs hA hq
      exact load_word (b := A.nzB + BitVec.ofNat 64 (32 * i)) (by rw [e22, q57]; exact BitVec.add_zero _) (by rw [toNat_ofNat_of (by omega)]; exact p2)
  have pl : ∀ {i : Nat}, i < D.nz.length → pos D i < 2 ^ 64 := fun hi ↦ by have := (posAt h hi fun _ _ ↦ rfl).2.2; omega
  have rg : ∀ {i : Nat}, i < D.nz.length → Reg (Fixs A D) (A.nzB + BitVec.ofNat 64 (32 * i)) 8 := fun hi ↦ (posAt h hi fun _ _ ↦ rfl).1
  obtain ⟨g, hA⟩ := hA
  obtain ⟨hT, hK⟩ := hA.p.p
  obtain ⟨hr1, hbyte⟩ := occ_byte h hwW fun q hq ↦ fixAt hs hA hq
  have hocc : noOcc.eval ((cS1 (pd b)).envAt k g st.data) = !D.occ.getD w false := by
    refine occ_eval (a := A.occB + BitVec.ofNat 64 w) ?_ hbyte
    rw [← hT.g57]
    exact Env.base_eq (env := (cS1 (pd b)).envAt k g st.data) (b := g 57) (n := 1) rfl
  rw [ho] at hocc
  have g45 : g 45 = BitVec.ofNat 64 D.nz.length := hA.p.con 45 (by decide) (show 45 < 50 by decide)
  have g40 : g 40 = A.nzB := hA.p.con 40 (by decide) (show 40 < 50 by decide)
  have one : (eqS (v 45) (.lit 1)).eval ((cS1 (pd b)).envAt k g st.data) = decide (D.nz.length = 1) := by
    rw [ev_eq]
    refine decide_eq_decide.mpr ?_
    show g 45 = BitVec.ofNat 64 1 ↔ _
    rw [g45]
    exact ⟨fun e ↦ ofNat_inj (by omega) (by decide) e, fun e ↦ by rw [e]⟩
  have hP0 : Pre c b1 w g := ⟨hT.toWin, hT.g56⟩
  -- the two ways
  refine Eventually.bindR (P := fun st ↦ (∃ g, D.nz.length = 1 ∧ AT A D c m S k b [b1] d (cB0 (pd b)) (fun g d ↦ (Pre c b1 w g ∧ g 57 = A.nzB + BitVec.ofNat 64 (32 * 0)) ∧ Kd A D c w d) g st) ∨
    ∃ g, 2 ≤ D.nz.length ∧ AT A D c m S k b [b1] d (cB1 (pd b)) (fun g d ↦ (Pre c b1 w g ∧ g 61 = BitVec.ofNat 64 D.nz.length ∧ g 62 = BitVec.ofNat 64 0 ∧
      g 57 = A.nzB + BitVec.ofNat 64 (32 * (0 + D.nz.length / 2))) ∧ Kd A D c w d) g st) ?_ fun st1 h1 ↦ ?_
  · refine C.go sS1 hA (rx1 (by rw [hT.g57]; exact hr1)) noOwn (kS1 b) (fun q hq ↦ ?_) (fun e he ↦ ?_) fun e he hcs SS st2 hm hck hpc ↦ ?_
    · rw [dS1w, List.mem_singleton] at hq
      subst hq
      show (!(ltS (v 53) (v 44)).eval _) = !true
      congr 1
      rw [ev_ult]
      refine decide_eq_true ?_
      show (g 53).toNat < (g 44).toNat
      rw [hT.g53, hA.p.con 44 (by decide) (show 44 < 50 by decide)]
      show _ < (BitVec.ofNat 64 D.occ.size).toNat
      have := (sizes f).1
      rw [f.occ, toNat_ofNat_of (by omega), toNat_ofNat_of (by omega)]; exact hwW
    · simp only [eS1w, eS1, List.mem_cons, List.not_mem_nil, or_false] at he; rcases he with rfl | rfl | rfl | rfl <;> trivial
    simp only [eS1w, eS1, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · have := hcs (zeroS (v 45), true) (by simp [failE])
      rw [zero_eval] at this
      have h0 : g 45 = 0 := of_decide_eq_true this
      rw [g45] at h0
      have := ofNat_inj (b := 0) (by omega) (by decide) h0; omega
    · have := hocc.symm.trans (hcs (noOcc, true) (by simp [Ed.to])); cases this
    · have hl : D.nz.length = 1 := by
        have := hcs (.not (eqS (v 45) (.lit 1)), false) (by simp [Ed.to])
        have e : (!(eqS (v 45) (.lit 1)).eval ((cS1 (pd b)).envAt k g st.data)) = false := this
        rw [one] at e; simpa using e
      have q57 : g 40 = A.nzB + BitVec.ofNat 64 (32 * 0) := g40.trans (BitVec.add_zero _).symm
      refine Exists.elim (C.to (own := []) (rx := [(57, 8)]) (P' := fun g d ↦ (Pre c b1 w g ∧ g 57 = A.nzB + BitVec.ofNat 64 (32 * 0)) ∧ Kd A D c w d) hA sS1 noOwn sCut hm hpc
        ((Bool.and_eq_true _ _).mp hck).1 (by simp) (rx1 (g := gOf _ _) (by show Reg (Fixs A D) (g 40) 8; rw [q57]; exact rg hn0)) noOwn (fun q hq ↦ ?_) (fun _ hq ↦ by cases hq) fun q ↦
        ⟨⟨hP0.of fun i hi ↦ ChunkWalk.gOf_low (N := 57) (by rfl) _ hi, q57⟩, rest hK q⟩) fun g1 h1 ↦ .done _ (.inl ⟨g1, hl, h1⟩)
      have hq : q ∈ [(Sym.var 40, 22, (0 : Int))] := hq
      rw [List.mem_singleton] at hq
      subst hq
      exact (BitVec.add_zero _).symm
    · have hl : ¬ D.nz.length = 1 := by
        have := hcs (.not (eqS (v 45) (.lit 1)), true) (by simp [Ed.to])
        have e : (!(eqS (v 45) (.lit 1)).eval ((cS1 (pd b)).envAt k g st.data)) = true := this
        rw [one] at e; simpa using e
      have eh : ∀ env : Env, env.vars 45 = BitVec.ofNat 64 D.nz.length → env.vars 40 = A.nzB → (nzS (shrS (v 45) 1)).eval env = A.nzB + BitVec.ofNat 64 (32 * (0 + D.nz.length / 2)) := fun env e1 e2 ↦
        (nz_eval e2 (half_eval (s := v 45) e1 (by omega)) (by omega)).trans (by rw [Nat.zero_add])
      have q57 := eh ((cS1 (pd b)).envAt k g st.data) g45 g40
      refine Exists.elim (C.to (own := []) (rx := [(57, 8)]) (P' := fun g d ↦ (Pre c b1 w g ∧ g 61 = BitVec.ofNat 64 D.nz.length ∧ g 62 = BitVec.ofNat 64 0 ∧
          g 57 = A.nzB + BitVec.ofNat 64 (32 * (0 + D.nz.length / 2))) ∧ Kd A D c w d) hA sS1 noOwn sCut hm hpc
        ((Bool.and_eq_true _ _).mp hck).1 (by simp) (rx1 (g := gOf _ _) (by
          show Reg (Fixs A D) ((nzS (shrS (v 45) 1)).eval ((cS1 (pd b)).envAt k g st.data)) 8; rw [q57]; exact rg (by omega))) noOwn (fun q hq ↦ ?_) (fun _ hq ↦ by cases hq) fun q ↦
        ⟨⟨hP0.of fun i hi ↦ ChunkWalk.gOf_low (N := 57) (by rfl) _ hi, g45, rfl, q57⟩, rest hK q⟩) fun g1 h1 ↦ .done _ (.inr ⟨g1, by omega, h1⟩)
      have hq : q ∈ [(nzS midS, 22, (0 : Int))] := hq
      rw [List.mem_singleton] at hq
      subst hq
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      refine Eq.trans ?_ q57.symm
      exact mid0 (n := D.nz.length) g40 g45 rfl (by omega)
  rcases h1 with ⟨g1, hl, h1⟩ | ⟨g1, hl, h1⟩
  · -- one nonzero in all
    obtain ⟨⟨hP, q57⟩, hK⟩ := h1.p.p
    have el := load h1 sCut q57 hn0
    obtain ⟨a1, a2⟩ := at_eval (env := (cB0 (pd b)).envAt k g1 st1.data) hP.1.g53 hw17
    have S0 : ∀ t, cntB D t = if pos D 0 < t then 1 else 0 := fun t ↦ by
      have := (Srch.start hn0 f t); rw [hl] at this; rw [this.last f, Nat.zero_add]
    refine C.go sCut h1 (rx1 (by rw [q57]; exact rg hn0)) noOwn (kB0 b) no_dead (fun e he ↦ ?_) fun e he hcs SS st2 hm hck hpc ↦ ?_
    · simp only [eB0, List.mem_singleton] at he; subst he; trivial
    simp only [eB0, List.mem_singleton] at he
    subst he
    simp only at hck
    split at hck
    swap
    · cases hck
    rename_i r hr
    simp only [Bool.and_eq_true, beq_iff_eq] at hck
    obtain ⟨hed, rfl⟩ := hck
    refine .done _ (C.to (own := []) (rx := []) (P' := fun g d ↦ Own D c b1 w g ∧ Kd A D c w d) h1 (show Shape (L (pd b)) [(57, 8)] [] (cB0 (pd b)) from sCut) noOwn sCut hm hpc hed (by simp) (by simp) noOwn
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun q ↦ ⟨?_, rest hK q⟩)
    have hP' : Pre c b1 w (gOf [(64, .bin .merge .W8 (.lit 0) (bit (ltS ld0 atS))), (65, bit (ltS ld0 toS))] ((cB0 (pd b)).envAt k g1 st1.data)) :=
      hP.of fun i hi ↦ ChunkWalk.gOf_low (N := 57) (by rfl) _ hi
    refine ⟨hP'.1, hP'.2, ?_, ?_⟩
    · show BinOp.apply .merge .W8 (BitVec.ofNat 64 0) ((bit (ltS ld0 atS)).eval _) = BitVec.ofNat 64 (cntB D (w <<< 10))
      rw [bit_eval el a1 (pl hn0) t1, S0]
      by_cases hc : pos D 0 < w <<< 10 <;> simp only [hc, ite_true, ite_false] <;> decide
    · show (bit (ltS ld0 toS)).eval _ = BitVec.ofNat 64 (cntB D ((w + 1) <<< 10))
      rw [bit_eval el a2 (pl hn0) t2, S0]
  · -- the first search
    refine Eventually.bindR (search (Q := Pre c b1 w) (tS := atS) (t := w <<< 10) (X := cB1 (pd b)) (Y := cB3 (pd b)) hp h hs (Nat.le_of_lt hwc) (kB1 b) sCut sCut rfl rfl rfl rfl t1
      (fun g g' e q ↦ q.of fun i hi ↦ e i (by omega) (by omega) (by omega)) (fun env q ↦ (at_eval q.1.g53 hw17).1) _ 0 g1 st1 hl (Srch.start hn0 f _) h1) fun st2 ⟨g2, bs, hB, h2⟩ ↦ ?_
    obtain ⟨⟨hP, q62, q57⟩, hK⟩ := h2.p.p
    have hbl := hB.len
    have el := load h2 sCut q57 (by omega)
    have g45 : g2 45 = BitVec.ofNat 64 D.nz.length := h2.p.con 45 (by decide) (show 45 < 50 by decide)
    have g40 : g2 40 = A.nzB := h2.p.con 40 (by decide) (show 40 < 50 by decide)
    have a1 := (at_eval (env := (cB3 (pd b)).envAt k g2 st2.data) hP.1.g53 hw17).1
    have q64 : (addS (v 62) (bit (ltS ld0 atS))).eval ((cB3 (pd b)).envAt k g2 st2.data) = BitVec.ofNat 64 (D.first w) :=
      (add_eval (env := (cB3 (pd b)).envAt k g2 st2.data) (s := v 62) q62 (bit_eval el a1 (pl (by omega)) t1)).trans (congrArg (BitVec.ofNat 64) (hB.last f).symm)
    have q57' : (nzS (shrS (v 45) 1)).eval ((cB3 (pd b)).envAt k g2 st2.data) = A.nzB + BitVec.ofNat 64 (32 * (0 + D.nz.length / 2)) :=
      (nz_eval (env := (cB3 (pd b)).envAt k g2 st2.data) g40 (half_eval (env := (cB3 (pd b)).envAt k g2 st2.data) (s := v 45) g45 (by omega)) (by omega)).trans (by rw [Nat.zero_add])
    refine Eventually.bindR (P := fun st ↦ ∃ g, AT A D c m S k b [b1] d (cB2 (pd b)) (fun g d ↦ ((Pre c b1 w g ∧ g 64 = BitVec.ofNat 64 (D.first w)) ∧ g 61 = BitVec.ofNat 64 D.nz.length ∧
      g 62 = BitVec.ofNat 64 0 ∧ g 57 = A.nzB + BitVec.ofNat 64 (32 * (0 + D.nz.length / 2))) ∧ Kd A D c w d) g st) ?_ fun st3 ⟨g3, h3⟩ ↦ ?_
    · refine C.go sCut h2 (rx1 (by rw [q57]; exact rg (by omega))) noOwn (kB3 b) no_dead (fun e he ↦ ?_) fun e he hcs SS st3 hm hck hpc ↦ ?_
      · simp only [eB3, List.mem_singleton] at he; subst he; trivial
      simp only [eB3, List.mem_singleton] at he
      subst he
      refine .done _ (C.to (own := []) (rx := [(57, 8)]) h2 (show Shape (L (pd b)) [(57, 8)] [] (cB3 (pd b)) from sCut) noOwn sCut hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp)
        (rx1 (g := gOf _ _) (by
          show Reg (Fixs A D) ((nzS (shrS (v 45) 1)).eval ((cB3 (pd b)).envAt k g2 st2.data)) 8; rw [q57']; exact rg (by omega))) noOwn (fun q hq ↦ ?_) (fun _ hq ↦ by cases hq) fun q ↦
        ⟨⟨⟨hP.of fun i hi ↦ ChunkWalk.gOf_low (N := 57) (by rfl) _ hi, q64⟩, g45, rfl, q57'⟩, rest hK q⟩)
      have hq : q ∈ [(nzS midS, 22, (0 : Int))] := hq
      rw [List.mem_singleton] at hq
      subst hq
      refine Eq.trans ?_ (BitVec.add_zero _).symm
      refine Eq.trans ?_ q57'.symm
      exact mid0 (n := D.nz.length) g40 g45 rfl (by omega)
    -- the second search
    refine Eventually.bindR (search (Q := fun g ↦ Pre c b1 w g ∧ g 64 = BitVec.ofNat 64 (D.first w)) (tS := toS) (t := (w + 1) <<< 10) (X := cB2 (pd b)) (Y := cB4 (pd b)) hp h hs (Nat.le_of_lt hwc) (kB2 b)
      sCut sCut rfl rfl rfl rfl t2 (fun g g' e q ↦ ⟨q.1.of fun i hi ↦ e i (by omega) (by omega) (by omega), (e 64 (by decide) (by decide) (by decide)).trans q.2⟩)
      (fun env q ↦ (at_eval q.1.1.g53 hw17).2) _ 0 g3 st3 hl (Srch.start hn0 f _) h3) fun st4 ⟨g4, bs', hB', h4⟩ ↦ ?_
    obtain ⟨⟨⟨hP, q64⟩, q62, q57⟩, hK⟩ := h4.p.p
    have hbl := hB'.len
    have el := load h4 sCut q57 (by omega)
    have a2 := (at_eval (env := (cB4 (pd b)).envAt k g4 st4.data) hP.1.g53 hw17).2
    have q65 : (addS (v 62) (bit (ltS ld0 toS))).eval ((cB4 (pd b)).envAt k g4 st4.data) = BitVec.ofNat 64 (D.first (w + 1)) :=
      (add_eval (env := (cB4 (pd b)).envAt k g4 st4.data) (s := v 62) q62 (bit_eval el a2 (pl (by omega)) t2)).trans (congrArg (BitVec.ofNat 64) (hB'.last f).symm)
    refine C.go sCut h4 (rx1 (by rw [q57]; exact rg (by omega))) noOwn (kB4 b) no_dead (fun e he ↦ ?_) fun e he hcs SS st5 hm hck hpc ↦ ?_
    · simp only [eB4, List.mem_singleton] at he; subst he; trivial
    simp only [eB4, List.mem_singleton] at he
    subst he
    refine .done _ (C.to (own := []) (rx := []) h4 (show Shape (L (pd b)) [(57, 8)] [] (cB4 (pd b)) from sCut) noOwn sCut hm hpc ((Bool.and_eq_true _ _).mp hck).1 (by simp) (by simp) noOwn
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) fun q ↦ ⟨?_, rest hK q⟩)
    have hP' : Pre c b1 w (gOf [(65, addS (v 62) (bit (ltS ld0 toS)))] ((cB4 (pd b)).envAt k g4 st4.data)) := hP.of fun i hi ↦ ChunkWalk.gOf_low (N := 57) (by rfl) _ hi
    exact ⟨hP'.1, hP'.2, q64, q65⟩

#guard_axioms toC

end

end

end ProverX64V3Clmul.Whir.FillStrips
