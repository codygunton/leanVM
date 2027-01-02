module

public import ProverX64V3Clmul.Whir.Project.Body.FinPat
import all ProverX64V3Clmul.Whir.Project.Body.FinWalks
import all ProverX64V3Clmul.Whir.Project.Body.FinChecks

/-!
# The closure of `Terms::project`: a claim of the finish, up to its products

- `pat_step`: from a pattern to its first claim, or past a pattern without claims. `cl_next`: from a claim to the next one, or past the pattern.
- `cl_open`, `cl_walk`: the claim's range is cut to the projection's; an empty one adds nothing. None of the code's panics is reached.
-/

namespace ProverX64V3Clmul.Whir.Project.Body.Fin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Project.Walk
open ProverX64V3Clmul.Whir.ChunkWalk
open ProverAsm.Model.Whir.StackOpen (Projection)

public section

/-- Two addresses in one object. -/
theorem ptr_eq {c : BitVec 64} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : c + BitVec.ofNat 64 a = c + BitVec.ofNat 64 b ↔ a = b :=
  ⟨fun h ↦ by have := congrArg BitVec.toNat h; simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this; have := c.isLt; omega, fun h ↦ by rw [h]⟩

/-- The end of a loop by a count that goes up by one. -/
theorem inc_lt [Kraken.Labels] {E : Env} {i j : Nat} {v : Bool} (h : (SBool.not (.cmp .ult .W64 (.bin .add .W64 (.var i) (.lit 1)) (.var j))).eval E = v) (hi : (E.vars i).toNat + 1 < 2 ^ 64) :
    ((E.vars i).toNat + 1 < (E.vars j).toNat) = (v = false) := by
  have e : (Sym.eval E (.bin .add .W64 (.var i) (.lit 1))).toNat = (E.vars i).toNat + 1 := by
    show (BinOp.apply .add .W64 (E.vars i) (BitVec.ofNat 64 1)).toNat = _
    rw [add64, BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [← h, SBool.eval, ev_ult, Bool.not_eq_false', decide_eq_true_eq, e]; rfl

variable [Host] {x : Fx} {k kf ka kd : Nat} {y : Project.Lay} {t : Nat} {o : BitVec 64} {b : Pt} {Q : Projection} {p i : Nat} {R : Array E} {g : Nat → BitVec 64} {st : MachineState}

theorem Tk.clmLt (T : Tk x k kf ka kd y t o) (hp : p < y.P) : (y.pat p).claims.length < 2 ^ 61 := by
  have hm := objs_pat hp (q := (y.cps p, (y.pat p).claims)) (by simp)
  have := Ok.short T.ok (T.inm.objs _ hm).1 fun q hq ↦ T.rd q (.inl ⟨_, hm, hq⟩)
  simp only at this; omega

theorem Tk.rngLt (T : Tk x k kf ka kd y t o) {c : Nat} (hc : c < y.T.ranges.length) : (y.T.ranges.getD c (0, 0)).1 < 2 ^ 64 ∧ (y.T.ranges.getD c (0, 0)).2 < 2 ^ 64 := by
  have hm : (y.rgp, y.T.ranges.flatMap fun r ↦ [r.1, r.2]) ∈ y.objs := List.mem_append_left _ (by simp)
  have h : ∀ i < (y.T.ranges.flatMap fun r ↦ [r.1, r.2]).length, (y.T.ranges.flatMap fun r ↦ [r.1, r.2]).getD i 0 < 2 ^ 64 := fun i hi ↦ LibcWitness.WordAt.lt64 ((T.inm.objs _ hm).2 i hi)
  have hall : ∀ v ∈ (y.T.ranges.flatMap fun r ↦ [r.1, r.2]), v < 2 ^ 64 := fun v hv ↦ by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    have := h i hi
    rwa [List.getD_eq_getElem _ _ hi] at this
  have hmem : y.T.ranges.getD c (0, 0) ∈ y.T.ranges := by rw [List.getD_eq_getElem _ _ hc]; exact List.getElem_mem hc
  exact ⟨hall _ (List.mem_flatMap.mpr ⟨_, hmem, by simp⟩), hall _ (List.mem_flatMap.mpr ⟨_, hmem, by simp⟩)⟩

omit [Host] in
theorem v4163 : rv E4163.S1 .r12 = .bin .add .W64 (.var 197) (.bin .mul .W64 (.var 198) (.lit 8)) ∧
    wat E4163.S1 0 48 = .bin .add .W64 (.var 70) (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 (.var 196) (.var 64)) (.bin .mul .W64 (.bin .mul .W64 (.var 196) (.var 64)) (.lit 2))) (.lit 8)) ∧
    keepsG [93, 94, 195] f4163n = true ∧ keepsG [93, 94, 195, 196] f4163c = true ∧ keepsG [93, 94, 195, 196, 95, 200] f4189c = true := by decide +kernel

/-- The ghosts of `L` that an edge keeps, and those below `93`. -/
theorem keep_lo {L : List Nat} {σ : List (Nat × Sym)} {E : Env} (h : keepsG L σ = true) : ∀ j, 18 ≤ j → j < 93 → gOf σ E j = E.vars j := fun _ _ hj ↦ keepsG_out h (.inl hj)

/-- **To the next pattern.** -/
theorem to_next (F : AtF y t o b Q (rowP y Q (p + 1)) g st.data) {A : Cut2} {S : SState} {cs : List (SBool × Bool)} {st' : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop} (T : Tk x k kf ka kd y t o)
    (H : HAt x k A (six y t b) P g st) (K : Kp y g) (v196 : (g 196).toNat = p) (hp : p + 1 < y.P) (hP : y.P < 2 ^ 58) (hl : (⟨cs, S, .at c4163p.i⟩ : Leaf).Holds (A.envAt k g st.data) k st')
    (he : edgeC 11984 f4163n A c4163p S = true) : ∃ g', HAt x k c4163p (six y t b) (AtPat y t o b Q (p + 1)) g' st' :=
  ⟨_, H.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.f.gh) T.F hl he fun _ hs ↦ ⟨F.calm (keep_lo v4163.2.2.1) hs,
    K.to fun _ hj ↦ keepsG_out v4163.2.2.1 (.inr hj), hp, by
      show (BinOp.apply .add .W64 (g 196) (BitVec.ofNat 64 1)).toNat = _
      rw [add64, BitVec.toNat_add, v196, BitVec.toNat_ofNat]; omega⟩⟩

/-- **From a pattern to its first claim**, or past it. -/
theorem pat_step (T : Tk x k kf ka kd y t o) (H : HAt x k c4163 (six y t b) (AtPatR y t o b Q p) g st) :
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ Next x k y t o b Q p st' ∨ ∃ g', HAt x k c4193p (six y t b) (AtCl y t o b Q p 0 (rowC y Q p 0)) g' st') st := by
  have n := T.nums
  have A := H.p.at_
  have hp := A.hp
  have hlt := Tk.clmLt T hp
  have v198 : (g 198).toNat = (y.pat p).claims.length := by rw [H.p.v198]; exact ChunkWalk.toNat_ofNat_of (by omega)
  have v195 := A.kp.v195
  have v196 := A.v196
  have v64 := (A.f.gh.nv n).v64
  have hP : y.P < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by have := n.lohi; have := n.hiB; omega)) n.PB
  have skip : (y.pat p).claims.length = 0 → rowP y Q p = rowP y Q (p + 1) := fun h ↦ by rw [← rowC_last hp, h]; rfl
  refine H.walk T.ok T.pc E4163 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have c1 := (inc_lt hl.2.1.1 (by show (g 196).toNat + 1 < _; omega)).mp.mt (by decide)
    have c2 := condT hl.2.1.2.1 (by num_simp; omega)
    rw [env_vars, v196, v195] at c1; num_at c2
    have e : p + 1 = y.P := by omega
    have F := A.f
    rw [skip (by omega), e] at F
    exact .done _ (.inl (.inr ⟨e, _, H.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.gh) T.F hl g4163e fun _ hs ↦ F.calm (fun _ _ _ ↦ rfl) hs⟩))
  · have c1 := (inc_lt hl.2.1.1 (by show (g 196).toNat + 1 < _; omega)).mpr rfl
    have c2 := condT hl.2.1.2.1 (by num_simp; omega)
    rw [env_vars, v196, v195] at c1; num_at c2
    have F := A.f
    rw [skip (by omega)] at F
    exact .done _ (.inl (.inl (to_next F T H A.kp v196 (by omega) hP hl g4163n)))
  · have c2 := condF hl.2.1.1 (by num_simp; omega)
    num_at c2
    refine .done _ (.inr ⟨_, H.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.f.gh) T.F hl g4163c fun _ hs ↦ ?_⟩)
    have k4 := v4163.2.2.2.1
    refine ⟨A.f.calm (keep_lo k4) hs, A.kp.to fun j hj ↦ keepsG_out k4 (.inr (by revert hj; simp; omega)), hp, by rw [keepsG_out k4 (.inr (by simp))]; exact v196, by omega, ?_, ?_, ?_⟩
    · show g 197 = _
      rw [H.p.v197]; exact (BitVec.add_zero _).symm
    · show Sym.eval _ (rv E4163.S1 .r12) = _
      rw [v4163.1]
      show BinOp.apply .add .W64 (g 197) (BinOp.apply .mul .W64 (g 198) (BitVec.ofNat 64 8)) = _
      rw [add64, mul64, H.p.v197, H.p.v198, ← BitVec.ofNat_mul, Nat.mul_comm]
    · show Sym.eval _ (wat E4163.S1 0 48) = _
      rw [v4163.2.1]
      show BinOp.apply .add .W64 (g 70) (Sym.eval _ (.bin .mul .W64 _ _)) = _
      rw [add64, nv_eval _ (by num_simp)]; num_simp
      rw [v196, v64, A.f.gh 70 (by decide) (by decide), show (p * len y t + p * len y t * 2) * 8 = 24 * (p * len y t) by omega]; rfl

/-- **From a claim to the next one**, or past the pattern. -/
theorem cl_next (T : Tk x k kf ka kd y t o) (H : HAt x k c4189 (six y t b) (AtCl y t o b Q p i (rowC y Q p (i + 1))) g st) :
    Eventually (x.c.tr (six y t b ++ x.old)) (fun st' ↦ Next x k y t o b Q p st' ∨ ∃ g', HAt x k c4193p (six y t b) (AtCl y t o b Q p (i + 1) (rowC y Q p (i + 1))) g' st') st := by
  have n := T.nums
  have A := H.p
  have hp := A.hp
  have hi := A.hi
  have hlt := Tk.clmLt T hp
  have v195 := A.kp.v195
  have v196 := A.v196
  have hP : y.P < 2 ^ 58 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left _ (by have := n.lohi; have := n.hiB; omega)) n.PB
  have last : i + 1 = (y.pat p).claims.length → AtF y t o b Q (rowP y Q (p + 1)) g st.data := fun h ↦ by
    have F := A.f; rw [h, rowC_last hp] at F; exact F
  have hend : ∀ v, (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.var 201)) (.var 95)).eval (c4189.envAt k g st.data) = v → v = decide (i + 1 = (y.pat p).claims.length) := fun v h ↦ by
    rw [ev_eq] at h
    rw [← h, decide_eq_decide]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 201) = g 95 ↔ _
    rw [add64, A.v201, A.v95, BitVec.add_comm, shift_add, ptr_eq (by omega) (by omega)]; omega
  refine H.walk T.ok T.pc E4189 ⟨trivial, trivial, trivial, trivial⟩ ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
  · have c1 := (inc_lt hl.2.1.1 (by show (g 196).toNat + 1 < _; omega)).mp.mt (by decide)
    have c2 := of_decide_eq_true (hend _ hl.2.1.2.1).symm
    rw [env_vars, v196, v195] at c1
    have e : p + 1 = y.P := by omega
    have F := last c2
    rw [e] at F
    exact .done _ (.inl (.inr ⟨e, _, H.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.gh) T.F hl g4189e fun _ hs ↦ F.calm (fun _ _ _ ↦ rfl) hs⟩))
  · have c1 := (inc_lt hl.2.1.1 (by show (g 196).toNat + 1 < _; omega)).mpr rfl
    have c2 := of_decide_eq_true (hend _ hl.2.1.2.1).symm
    rw [env_vars, v196, v195] at c1
    exact .done _ (.inl (.inl (to_next (last c2) T H A.kp v196 (by omega) hP hl g4189n)))
  · have c2 := of_decide_eq_false (hend _ hl.2.1.1).symm
    have k4 := v4163.2.2.2.2
    refine .done _ (.inr ⟨_, H.to T.ok (gd0 T (L.cut_shape _ _ _ _ _ _ _ _ _) rfl fun _ _ h ↦ h.f.gh) T.F hl g4189c fun _ hs ↦
      ⟨A.f.calm (keep_lo k4) hs, A.kp.to fun j hj ↦ keepsG_out k4 (.inr (by revert hj; simp; omega)), hp, by rw [keepsG_out k4 (.inr (by simp))]; exact v196, by omega, ?_,
        by rw [keepsG_out k4 (.inr (by simp))]; exact A.v95, by rw [keepsG_out k4 (.inr (by simp))]; exact A.v200⟩⟩)
    show BinOp.apply .add .W64 (BitVec.ofNat 64 8) (g 201) = _
    rw [add64, A.v201, BitVec.add_comm, shift_add]; rfl

/-! ## The claim's range -/

omit [Host] in
theorem w4193 : (c4193.words.all fun w ↦ !(Nat.ble 33 w.r) || (w == ⟨33, 0, 8, .var 96⟩ || w == ⟨34, 0, 8, .var 98⟩ || w == ⟨34, 8, 8, .var 99⟩)) = true ∧
    openOk c4193p c4193 [96, 97, 98, 99] [(33, 0), (34, 0), (34, 8)] = true := by decide +kernel

omit [Host] in
theorem W8.at0 {d : DataMem} {a v : BitVec 64} (h : W8 d a v) : W8 d (a + BitVec.ofNat 64 0) v := by rwa [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a]

/-- **The claim and its range.** -/
theorem cl_open (T : Tk x k kf ka kd y t o) (H : HAt x k c4193p (six y t b) (AtCl y t o b Q p i R) g st) : ∃ g', HAt x k c4193 (six y t b) (AtRn y t o b Q p i R) g' st := by
  have A := H.p
  have hp := A.hp
  have hi := A.hi
  have hc : clm y p i < y.T.ranges.length := (Sh.of T A.f.pj).clm p hp _ (by unfold clm; rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi)
  obtain ⟨-, -, -, hcl⟩ := Tk.clmW T hp
  obtain ⟨i1, w1⟩ := hcl i hi
  obtain ⟨i2, w2, w3⟩ := Tk.rngW T hc
  refine H.opens T.ok [96, 97, 98, 99] [(33, 0), (34, 0), (34, 8)] (fun j ↦ if j = 96 then BitVec.ofNat 64 (clm y p i) else if j = 97 then y.rgp + BitVec.ofNat 64 (16 * clm y p i) else
    if j = 98 then BitVec.ofNat 64 (y.T.ranges.getD (clm y p i) (0, 0)).1 else BitVec.ofNat 64 (y.T.ranges.getD (clm y p i) (0, 0)).2) w4193.2
    (T.good (W := []) (rd := [(201, 8), (97, 16)]) (ow := []) (al := [(.var 201, 33, 0), (.bin .add .W64 (.var 50) (.bin .shl .W64 (.var 96) (.lit 4)), 34, 0)]) ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl
      fun g d _ A ↦ ⟨A.cl.f.gh, fun q hq ↦ ?_, by simp, List.Pairwise.nil, fun q hq ↦ ?_⟩) (fun g' hg ↦ ?_) fun g' hg w hw hx u hu ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · show In _ (g 201) 8; rw [A.cl.v201]; exact i1
    · show In _ (g 97) 16; rw [A.v97]; exact i2
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨(201, 8), rfl, by decide, (BitVec.add_zero _).symm⟩
    · refine ⟨(97, 16), rfl, by decide, ?_⟩
      show BinOp.apply .add .W64 (g 50) (BinOp.apply .shl .W64 (g 96) (BitVec.ofNat 64 4)) = g 97 + 0#64
      rw [A.v97, A.v96, add64, shl64 _ (by decide), A.cl.f.gh 50 (by decide) (by decide), BitVec.add_zero, Kernels.nshl, Nat.mul_comm]; rfl
  · have k0 : ∀ j, j ∉ [96, 97, 98, 99] → g' j = g j := fun j hj ↦ by rw [hg, ite_eq_right hj]
    refine ⟨A.to (fun j hj ↦ k0 j (by revert hj; simp; omega)) ⟨fun j h1 h2 ↦ (k0 j (by simp; omega)).trans (A.f.gh j h1 h2), A.f.pj, A.f.sz, A.f.row⟩, ?_, ?_, ?_, ?_⟩ <;> rw [hg] <;> simp
  · have hw' := List.all_eq_true.mp w4193.1 w hw
    have h33 : Nat.ble 33 w.r = true := by simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hx; rw [Nat.ble_eq]; omega
    rw [h33] at hw'
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, beq_iff_eq] at hw'
    have e1 : (c4193.envAt k g' st.data).base 33 = y.cps p + BitVec.ofNat 64 (8 * i) := (rs_base (p := (201, 8)) rfl).trans (by show g' 201 = _; rw [hg]; simp; exact A.v201)
    have e2 : (c4193.envAt k g' st.data).base 34 = y.rgp + BitVec.ofNat 64 (16 * clm y p i) := (rs_base (p := (97, 16)) rfl).trans (by show g' 97 = _; rw [hg]; simp)
    rcases hw' with (rfl | rfl) | rfl
    · show st.data.dmem.get? ((c4193.envAt k g' st.data).base 33 + _) = some (NativeRustcX64.Sym.byteOf (g' 96) u)
      rw [e1, (Hp.readW H.hp T.ok i1 (i := 0) (by decide) (W8.at0 w1)).get hu, hg]; simp [clm]
    · show st.data.dmem.get? ((c4193.envAt k g' st.data).base 34 + _) = some (NativeRustcX64.Sym.byteOf (g' 98) u)
      rw [e2, (Hp.readW H.hp T.ok i2 (i := 0) (by decide) (W8.at0 w2)).get hu, hg]; simp
    · show st.data.dmem.get? ((c4193.envAt k g' st.data).base 34 + _) = some (NativeRustcX64.Sym.byteOf (g' 99) u)
      rw [e2, (Hp.readW H.hp T.ok i2 (i := 8) (by decide) w3).get hu, hg]; simp

end

end ProverX64V3Clmul.Whir.Project.Body.Fin
