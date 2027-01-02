module

public import ProverX64V3Clmul.Whir.BasisTerms.RingRows

/-!
# `Terms::lift`'s blocks: a ring added to the block

- `x_next`: eight values are added to eight elements. `xors`: all of a block of `64`.
- `c19_next`: the segment's next block, the next segment, or the ring's end. `blocks`, `segs`: the loops.
- `ring_run`: a ring, from the job's stage before it to the one after (`newAt`).
-/

namespace ProverX64V3Clmul.Whir.BasisTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.ChunkWalk
  ProverX64V3Clmul.Whir.Kernels
open ProverX64V3Clmul.Whir.BasisTermsClosure02 (code)

@[expose] public section

/-- The job's stage that adds ring `i`. -/
abbrev Nx [Kraken.Labels] (A : BasisTermsAt) (D : Dat) (i : Nat) : New := newXor A (rg D i).val

/-- **Eight values**, from `8 u` on, are next to add. -/
def Q74 (A : BasisTermsAt) (D : Dat) (m : MachineData) (h i d b u : Nat) (g : Nat → BitVec 64) : Prop :=
  Qv9 A D h i d b g ∧ 8 * u < segN (rg D i) b ∧ g 126 = BitVec.ofNat 64 (192 * u) ∧ g 127 = BitVec.ofNat 64 (24 * segN (rg D i) b) ∧ g 129 = lc m (3504 + 192 * u) ∧
    g 128 = ent A (1024 * h + (d + 64 * b + 8 * u))
def M74 (m : MachineData) (D : Dat) (h i d b u : Nat) (_ : Nat → BitVec 64) (d' : DataMem) : Prop := Arr m d' 3504 3 (8 * u) (segN (rg D i) b) (valW D h i d b)
abbrev T74 (u : Nat) : List Part := [(42, 1448, 0), (129, 192, 3504 + 192 * u)]

end

public section

variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {rt : Runtime} {k : Nat} {A : BasisTermsAt} {D : Dat} {nB : Nat} {N : New} {c : Claim}
  {m : MachineData} {S h i d b u a e n : Nat} {dT : DataMem} {Q : (Nat → BitVec 64) → Prop} {M : (Nat → BitVec 64) → DataMem → Prop} {g : Nat → BitVec 64}
  {st st' : MachineState}

/-! ## Eight values -/

/-- **Parts of the locals, and a region of elements**, are the claim's to write. -/
theorem own_ex (R : Rn tr rt k A D nB N c m S) {T : List Part} (hT : Parts m T g) {j n : Nat} (hw : WrReg (Xc A D nB N c m S) (g j) n) :
    Own L.F (Xc A D nB N c m S) (Part.ws T ++ [(j, n)]) g := by
  have hl := own_at R.h R.hS hT
  refine ⟨fun p hp ↦ ?_, List.pairwise_append.mpr ⟨hl.2, List.pairwise_singleton .., fun p hp q hq ↦ ?_⟩⟩
  · rcases List.mem_append.mp hp with hp | hp
    · exact .inr (hl.1 p hp)
    · obtain rfl := List.mem_singleton.mp hp; exact .inl hw
  · obtain rfl := List.mem_singleton.mp hq
    refine apart_of (hl.1 p hp).2.1 hw.2.1 fun x hx y hy e ↦ ?_
    have h1 := (hl.1 p hp).2.2 x hx
    have h2 := (hw.2.2 y hy).out
    have h1 : (rspOf m).toNat - S ≤ (g p.1 + BitVec.ofNat 64 x).toNat ∧ (g p.1 + BitVec.ofNat 64 x).toNat + 48 < (rspOf m).toNat := h1
    rw [show g p.1 + BitVec.ofNat 64 x = _ from e] at h1
    exact R.h.off _ ((R.h.scrR _).2 ⟨h1.1, by show _ < (rspOf m).toNat + 8; omega⟩) (.inr h2)

omit [Host] in
theorem parts74 (h42 : g 42 = locP m) (hu : 8 * u < 64) (h1 : g 129 = lc m (3504 + 192 * u)) : Parts m (T74 u) g := by
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · simp only [T74, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact (parts_loc h42).at_ _ (List.mem_singleton_self _)
    · exact ⟨Nat.zero_lt_succ _, by show 3504 + 192 * u + 192 ≤ 6064; omega, h1⟩
  · simp only [T74, List.pairwise_cons, List.mem_singleton, forall_eq, List.not_mem_nil, false_implies, implies_true, List.Pairwise.nil, and_true]
    left; omega

omit [Host] in
theorem al74 [Kraken.Labels] {env : Env} (hq : Q74 A D m h i d b u env.vars) (b13 : env.base 13 = lc m 0) (b14 : env.base 14 = env.vars 129) (b15 : env.base 15 = env.vars 128) :
    ∀ q ∈ [((add (.ptr 13 8) (.var 126) : Sym), 14, (-3496 : Int)), (add (.var 93) (.var 126), 15, 160)], q.1.eval env = env.base q.2.1 + BitVec.ofInt 64 q.2.2 := fun q hq' ↦ by
  obtain ⟨hv, -, h126, -, h129, h128⟩ := hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq'
  rcases hq' with rfl | rfl
  · show BinOp.apply .add .W64 (env.base 13 + BitVec.ofInt 64 8) (env.vars 126) = env.base 14 + BitVec.ofInt 64 (-3496)
    rw [h126, b13, b14, h129, add64, lc, lc]
    bv_omega
  · show BinOp.apply .add .W64 (env.vars 93) (env.vars 126) = env.base 15 + BitVec.ofNat 64 160
    rw [h126, b15, h128, add64, show env.vars 93 = ent A (1024 * h + d + 64 * b) + BitVec.ofNat 64 160 from hv.1.1.1 93 (by decide), ent, ent, add_ofNat_add, add_ofNat_add, add_ofNat_add]
    congr 2; omega

/-- The eight elements are the claim's. -/
theorem wr8 (R : Rn tr rt k A D nB N c m S) (hst : c.start ≤ h) (hh : h < c.stop) {x j : Nat} (h42 : g 42 = locP m) (hx : x + 8 ≤ 1024) (hj : g j = ent A (1024 * h + x)) :
    WrReg (Xc A D nB N c m S) (g j) 192 := (own_out (n := 8) R hst hh h42 (by decide) hx hj).1

/-- **To the first eight values.** -/
theorem v_x (R : Rn tr rt k A D nB N c m S) (hst : c.start ≤ h) (hh : h < c.stop) (hA : At k A D nB N c m S c91 dT a e (Qv9 A D h i d b) (Mv m D h i d b) g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB N c m S c74 dT a e (Q74 A D m h i d b 0) (M74 m D h i d b 0) g' st') st := by
  obtain ⟨⟨⟨hq, hsg⟩, hb⟩, h125, h130, h131⟩ := hA.p.1.q
  have hT := parts_loc (g42 hA)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := seg_nums R hh hsg
  have hNn : segN (rg D i) b = 32 ∨ segN (rg D i) b = 64 := (segN_or (ring_shape R.h.inv.src hsg.ix) hb).imp (·.1) (·.1)
  obtain ⟨r1, r2, r3, r4⟩ := sub_le hb
  refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ hA hT (by simp) wc91 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  have hQ' : Q74 A D m h i d b 0 (gOf σB9174 (c91.envAt k g st.data)) := by
    refine ⟨⟨⟨⟨hq.keep (env := c91.envAt k g st.data) (by decide), hsg⟩, hb⟩, h125, h130, h131⟩, by omega, rfl, ?_, ?_, ?_⟩
    · refine (x3_eval (shl_eval (k := 6) (by decide) (show (Sym.var 125).eval (c91.envAt k g st.data) = _ from h125))).trans ?_
      congr 1; omega
    · show (Sym.ptr 13 (3504 : Nat)).eval (c91.envAt k g st.data) = _
      rw [ev_ptr]; exact congrArg (· + BitVec.ofNat 64 3504) (g42 hA)
    · show BinOp.apply .add .W64 (g 93) (BitVec.ofNat 64 (2 ^ 64 - 160)) = _
      rw [show g 93 = ent A (1024 * h + d + 64 * b) + BitVec.ofNat 64 160 from hq 93 (by decide), add64, show 1024 * h + (d + 64 * b + 8 * 0) = 1024 * h + d + 64 * b by omega]
      bv_omega
  have h42' : gOf σB9174 (c91.envAt k g st.data) 42 = locP m := by have h := g42 hA; exact h
  exact .done _ ⟨_, stepS (M := M74 m D h i d b 0) R.h (con_ok R.h) hA hA.p.1 (wsA := Part.ws P0) ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hm hpc eB9174 (own_at R.h R.hS hT).1 (by simp)
    (own_ex (T := T74 0) R (parts74 h42' (by decide) hQ'.2.2.2.2.1) (wr8 (x := d + 64 * b + 8 * 0) R hst hh h42' (by omega) hQ'.2.2.2.2.2))
    (al74 (env := c74.envAt k (gOf σB9174 (c91.envAt k g st.data)) st'.data) hQ' (h42'.trans (BitVec.add_zero _).symm) rfl rfl) (fun _ hq ↦ by cases hq) hQ'
    (Arr.keep hA.p.2 fun x h1 h2 ↦ keep_at (T := P0) (ex := []) R hA ⟨rfl, rfl, rfl, rfl⟩ hT (by simp) hm eB9174 (by omega) fun t ht ↦ by
      obtain rfl := List.mem_singleton.mp ht; exact .inr (by show 0 + 1448 ≤ x; omega))⟩

/-- **Eight values are added**: to the next eight, or to the block's end. -/
theorem x_next (R : Rn tr rt k A D nB (Nx A D i) c m S) (hst : c.start ≤ h) (hh : h < c.stop)
    (hA : At k A D nB (Nx A D i) c m S c74 dT a (1024 * h + (d + 64 * b + 8 * u)) (Q74 A D m h i d b u) (M74 m D h i d b u) g st) :
    Eventually tr (fun st' ↦ ∃ g', (8 * (u + 1) < segN (rg D i) b ∧
        At k A D nB (Nx A D i) c m S c74 dT a (1024 * h + (d + 64 * b + 8 * (u + 1))) (Q74 A D m h i d b (u + 1)) (M74 m D h i d b (u + 1)) g' st') ∨
      At k A D nB (Nx A D i) c m S c19 dT a (1024 * h + (d + 64 * b + segN (rg D i) b)) (Qv9 A D h i d b) noM g' st') st := by
  obtain ⟨hv9, hu, h126, h127, h129, h128⟩ := hA.p.1.q
  obtain ⟨⟨⟨hq, hsg⟩, hb⟩, h125, h130, h131⟩ := hv9
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := seg_nums R hh hsg
  have hr := ring_shape R.h.inv.src hsg.ix
  have hNn : segN (rg D i) b = 32 ∨ segN (rg D i) b = 64 := (segN_or hr hb).imp (·.1) (·.1)
  obtain ⟨r1, r2, r3, r4⟩ := sub_le hb
  have hT := parts74 (g42 hA) (by omega) h129
  have hl := own_at R.h R.hS hT
  have hw := wr8 (x := d + 64 * b + 8 * u) R hst hh (g42 hA) (by omega) h128
  have a1 := (nums R.h hh).1
  have hs : ShapeL L [] (Part.ws (T74 u) ++ [(128, 192)]) c74 := ⟨rfl, rfl, rfl, rfl⟩
  have n126 : Nm (c74.envAt k g st.data) (.var 126) (192 * u) := ⟨h126, by omega⟩
  have n127 : Nm (c74.envAt k g st.data) (.var 127) (24 * segN (rg D i) b) := ⟨h127, by omega⟩
  have n2 := (Nm.lit (env := c74.envAt k g st.data) 192 (by decide)).add n126 (by omega)
  have c0 := ev_not (n127.eq n2)
  have hnew : ∀ {st' : MachineState}, Match (c74.envAt k g st.data) wc74.S0 st'.data → ∀ x < 192, st'.data.dmem.get? (g 128 + BitVec.ofNat 64 x) =
      some (Nx A D i st.data.dmem (1024 * h + (d + 64 * b + 8 * u) + x / 24) (x % 24)) := fun {st'} hm x hx ↦ by
    have h1 := stored_get hm storeXor (b := g 128) (N := 192) rfl (Nat.le_refl _) hx
    rw [h1]
    refine congrArg some ?_
    show byteOf (BinOp.apply .xor .W64 ((c74.envAt k g st.data).load 15 (8 * (x / 8)) 8) ((c74.envAt k g st.data).load 14 (8 * (x / 8)) 8)) (x % 8) = _
    rw [xor64, byteOf_xor, byte_load _ _ _ (Nat.mod_lt _ (by decide)),
      Arr.load (env := c74.envAt k g st.data) hA.p.2 (r := 14) (p := 3504 + 192 * u) (x := 8 * u + x / 24) (l := x / 8 % 3) h129 (by omega) (by omega) (by omega) (by omega)]
    show _ = (st.data.dmem.get? (A.base + BitVec.ofNat 64 (24 * (1024 * h + (d + 64 * b + 8 * u) + x / 24) + x % 24))).getD 0 ^^^
      ((rg D i).val (1024 * h + (d + 64 * b + 8 * u) + x / 24)).toBytes.getD (x % 24) 0
    rw [show 1024 * h + (d + 64 * b + 8 * u) + x / 24 = 1024 * h + (d + 64 * b + (8 * u + x / 24)) by omega, val_in hr hsg.win hsg.dvd hsg.lt (by omega), byte_toBytes _ (Nat.mod_lt _ (by decide)),
      show x % 24 / 8 = x / 8 % 3 by omega, show x % 24 % 8 = x % 8 by omega]
    refine congrArg₂ (· ^^^ ·) (congrArg (fun q ↦ (st.data.dmem.get? q).getD 0) ?_) rfl
    show g 128 + _ = _
    rw [h128, ent, add_ofNat_add]; congr 2; omega
  have hkeep : ∀ {st' : MachineState} {σ : List (Nat × Sym)} {B : Cut2}, Match (c74.envAt k g st.data) wc74.S0 st'.data →
      edgeS L [] (loc ++ [(129, 192), (128, 192)]) σ c74 B wc74.S0 = true → M74 m D h i d b (u + 1) g st'.data.dmem := fun {st' σ B} hm hok ↦
    Arr.keep (hA.p.2.sub (by omega) (Nat.le_refl _)) fun x h1 h2 ↦ keep_at (T := T74 u) (ex := [(128, 192)]) R hA hs hT (fun p hp ↦ by obtain rfl := List.mem_singleton.mp hp; exact hw) hm hok (by omega) fun t ht ↦ by
      simp only [T74, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl <;> simp only <;> omega
  refine walkL R.hl R.hp R.h (con_ok R.h) hs hA hA.p.1 (by simp) (own_ex R hT hw) wc74 ⟨trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, trivial⟩
  · have h0 := of_decide_eq_true (c0.symm.trans hcd.1)
    have hu' : 8 * (u + 1) < segN (rg D i) b := by omega
    have h42' : gOf σB7474 (c74.envAt k g st.data) 42 = locP m := by have h := g42 hA; exact h
    have hQ' : Q74 A D m h i d b (u + 1) (gOf σB7474 (c74.envAt k g st.data)) := by
      refine ⟨⟨⟨⟨hq.keep (env := c74.envAt k g st.data) (by decide), hsg⟩, hb⟩, h125, h130, h131⟩, hu', n2.1.trans (by congr 1; omega), h127, ?_, ?_⟩
      · show BinOp.apply .add .W64 (g 129) (BitVec.ofNat 64 192) = _
        rw [h129, add64, lc, add_ofNat_add, lc]; exact congrArg (locP m + BitVec.ofNat 64 ·) (by omega)
      · show BinOp.apply .add .W64 (g 128) (BitVec.ofNat 64 192) = _
        rw [h128, add64, ent, ent, add_ofNat_add]; congr 2
    refine .done _ ⟨_, .inl ⟨hu', stepSW (b' := 1024 * h + (d + 64 * b + 8 * (u + 1))) (M := M74 m D h i d b (u + 1)) R.h (con_ok R.h) hA hA.p.1 (sts := Part.ws (T74 u)) hs (Lay.cutL_shape ..) hm hpc eB7474
      hl.1 (by omega) (show _ ≤ 1024 * nB by omega) h128 (by show 192 = 24 * _; omega) hw.2.2 (hnew hm) (by simp)
      (own_ex (T := T74 (u + 1)) R (parts74 h42' (by omega) hQ'.2.2.2.2.1) (wr8 (x := d + 64 * b + 8 * (u + 1)) R hst hh h42' (by omega) hQ'.2.2.2.2.2))
      (al74 (env := c74.envAt k (gOf σB7474 (c74.envAt k g st.data)) st'.data) hQ' (h42'.trans (BitVec.add_zero _).symm) rfl rfl) (fun _ hq ↦ by cases hq) hQ' (hkeep hm eB7474)⟩⟩
  · have h0 : 24 * segN (rg D i) b = 192 + 192 * u := Decidable.not_not.mp (of_decide_eq_false (c0.symm.trans hcd.1))
    exact .done _ ⟨_, .inr (stepSW (b' := 1024 * h + (d + 64 * b + segN (rg D i) b)) (M := noM) R.h (con_ok R.h) hA hA.p.1 (sts := Part.ws (T74 u)) hs (Lay.cutL_shape ..) hm hpc eB7419
      hl.1 (by omega) (show _ ≤ 1024 * nB by omega) h128 (by show 192 = 24 * _; omega) hw.2.2 (hnew hm) (by simp)
      (own_loc R.h R.hS (by have h := g42 hA; exact h)).own (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) ⟨⟨⟨hq, hsg⟩, hb⟩, h125, h130, h131⟩ trivial)⟩

/-- **All values of a block of `64`.** -/
theorem xors (R : Rn tr rt k A D nB (Nx A D i) c m S) (hst : c.start ≤ h) (hh : h < c.stop) : ∀ (n u : Nat) (g : Nat → BitVec 64) (st : MachineState), segN (rg D i) b ≤ 8 * (u + n) →
    At k A D nB (Nx A D i) c m S c74 dT a (1024 * h + (d + 64 * b + 8 * u)) (Q74 A D m h i d b u) (M74 m D h i d b u) g st →
    Eventually tr (fun st' ↦ ∃ g', At k A D nB (Nx A D i) c m S c19 dT a (1024 * h + (d + 64 * b + segN (rg D i) b)) (Qv9 A D h i d b) noM g' st') st
  | 0, u, g, st, hr, hA => by have := hA.p.1.q.2.1; omega
  | n + 1, u, g, st, hr, hA => (x_next R hst hh hA).bindR fun _ ⟨_, h1⟩ ↦ by
    rcases h1 with ⟨-, h1⟩ | h1
    · exact xors R hst hh n (u + 1) _ _ (by omega) h1
    · exact .done _ ⟨_, h1⟩

/-! ## The loops -/

/-- **After a block of `64`.** -/
theorem c19_next (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hA : At k A D nB N c m S c19 dT a (1024 * h + (d + 64 * b + segN (rg D i) b)) (Qv9 A D h i d b) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', (64 * (b + 1) < segL (rg D i) ∧ At k A D nB N c m S cBk dT a (1024 * h + (d + 64 * (b + 1))) (Qs A D h i d (b + 1) lBk) noM g' st') ∨
      (segL (rg D i) + d < 1024 ∧ At k A D nB N c m S cS dT a (1024 * h + (d + segL (rg D i))) (Qs A D h i (d + segL (rg D i)) 0 lD) noM g' st') ∨
      At k A D nB N c m S cZ dT a (1024 * h + 1024) (Qz A D h i) noM g' st') st := by
  obtain ⟨⟨⟨hq, hsg⟩, hb⟩, -, h130, h131⟩ := hA.p.1.q
  have hT := parts_loc (g42 hA)
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11⟩ := seg_nums R hh hsg
  have hr := ring_shape R.h.inv.src hsg.ix
  have hN := segN_or hr hb
  obtain ⟨r1, r2, r3, r4⟩ := sub_le hb
  have v : ∀ {j x : Nat}, j ∈ lM → W A D h i d b j = BitVec.ofNat 64 x → x < 2 ^ 64 → Nm (c19.envAt k g st.data) (.var j) x := fun hj e hx ↦ ⟨(hq _ hj).trans e, hx⟩
  have n94 := v (j := 94) (x := b) (by decide) rfl (by omega)
  have n90 := v (j := 90) (x := (segL (rg D i) + 63) / 64) (by decide) rfl (by omega)
  have n86 := v (j := 86) (x := d + segL (rg D i)) (by decide) rfl (by omega)
  have n83 := v (j := 83) (x := 1024) (by decide) rfl (by omega)
  have z : Nm (c19.envAt k g st.data) (.ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.lit 64) (.var 131)) (.var 130))) (.var 130) (.bin .sub .W64 (.lit 64) (.var 131))) 0 :=
    ⟨ite_zero (s := .var 130) h130, by decide⟩
  have c0 := z.and_self.eq (Nm.lit 0 (by decide))
  have c1 := (n94.add (Nm.lit 1 (by decide)) (by omega)).eq n90
  have c2 := ev_not (n86.ult n83)
  have hlast : b + 1 = (segL (rg D i) + 63) / 64 → 64 * b + segN (rg D i) b = segL (rg D i) := fun h ↦ by rcases hN with h' | h' <;> omega
  refine walkT (T := P0) R ⟨rfl, rfl, rfl, rfl⟩ hA hT (by simp) wc19 ⟨trivial, trivial, trivial, trivial, trivial⟩ ⟨fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_, fun st' ⟨hm, hcd, hpc⟩ ↦ ?_,
    fun st' ⟨_, hcd, _⟩ ↦ absurd rfl (of_decide_eq_false (c0.symm.trans hcd.1)), trivial⟩
  · have h1 := hlast (of_decide_eq_true (c1.symm.trans hcd.2.1))
    have h2 := of_decide_eq_true (c2.symm.trans hcd.1)
    rw [show d + 64 * b + segN (rg D i) b = 1024 by omega] at hA
    exact .done _ ⟨_, .inr (.inr (goT (T := P0) (T' := P0) (M' := noM) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eB19Z (parts_loc (by have h := g42 hA; exact h)) (by simp)
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq) ⟨W_ring (hq.sub (l' := lR) (by decide)), hsg.ix⟩ trivial))⟩
  · have h1 := hlast (of_decide_eq_true (c1.symm.trans hcd.2.1))
    have h2 : d + segL (rg D i) < 1024 := Decidable.not_not.mp (of_decide_eq_false (c2.symm.trans hcd.1))
    rw [show d + 64 * b + segN (rg D i) b = d + segL (rg D i) by omega] at hA
    exact .done _ ⟨_, .inr (.inl ⟨by omega, goT (T := P0) (T' := P0) (M' := noM) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eB19S (parts_loc (by have h := g42 hA; exact h)) (by simp)
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
      ⟨St.app (l := lW) (l' := [84]) (W_win ((hq.sub (l' := lW) (by decide)).keep (env := c19.envAt k g st.data) (by decide))) (.cons (hq 86 (by decide)) .nil),
        hsg.ix, hsg.win, Nat.dvd_add hsg.dvd (Nat.dvd_refl _), h2⟩ trivial⟩)⟩
  · have h1 := of_decide_eq_false (c1.symm.trans hcd.1)
    have h2 : 64 * (b + 1) < segL (rg D i) := by omega
    have h3 : segN (rg D i) b = 64 := by rcases hN with h' | h' <;> omega
    rw [show d + 64 * b + segN (rg D i) b = d + 64 * (b + 1) by omega] at hA
    refine .done _ ⟨_, .inl ⟨h2, goT (T := P0) (T' := P0) (M' := noM) R ⟨rfl, rfl, rfl, rfl⟩ (Lay.cutL_shape ..) hA hT hm hpc eB19B (parts_loc (by have h := g42 hA; exact h)) (by simp)
      (fun _ hq ↦ by cases hq) (fun _ hq ↦ by cases hq)
      ⟨St.app (l := lK) (l' := [93, 94, 95]) (W_seg ((hq.sub (l' := lK) (by decide)).keep (env := c19.envAt k g st.data) (by decide))) (.cons ?_ (.cons ?_ (.cons ?_ .nil))), hsg⟩ trivial⟩⟩
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 1536) (g 93) = ent A (1024 * h + d + 64 * (b + 1)) + BitVec.ofNat 64 160
      rw [show g 93 = ent A (1024 * h + d + 64 * b) + BitVec.ofNat 64 160 from hq 93 (by decide), add64, BitVec.add_comm, ent, ent, add_ofNat_add, add_ofNat_add, add_ofNat_add]
      congr 2
    · show BinOp.apply .add .W64 (g 94) (BitVec.ofNat 64 1) = _
      rw [show g 94 = _ from n94.1, add64, nadd]; rfl
    · show BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - 64)) (g 95) = BitVec.ofNat 64 (segRem (rg D i) (b + 1))
      rw [show g 95 = BitVec.ofNat 64 (segRem (rg D i) b) from hq 95 (by decide), add64, show segRem (rg D i) b = segRem (rg D i) (b + 1) + 64 by unfold segRem; omega, ← nadd]
      bv_omega

/-- **The blocks of `64` of a segment.** -/
theorem blocks (R : Rn tr rt k A D nB (Nx A D i) c m S) (hst : c.start ≤ h) (hh : h < c.stop) : ∀ (n b : Nat) (g : Nat → BitVec 64) (st : MachineState), segL (rg D i) ≤ 64 * (b + n) →
    64 * b < segL (rg D i) → At k A D nB (Nx A D i) c m S cBk dT a (1024 * h + (d + 64 * b)) (Qs A D h i d b lBk) noM g st →
    Eventually tr (fun st' ↦ ∃ g', (segL (rg D i) + d < 1024 ∧
        At k A D nB (Nx A D i) c m S cS dT a (1024 * h + (d + segL (rg D i))) (Qs A D h i (d + segL (rg D i)) 0 lD) noM g' st') ∨
      At k A D nB (Nx A D i) c m S cZ dT a (1024 * h + 1024) (Qz A D h i) noM g' st') st
  | 0, b, g, st, hr, hb, hA => by omega
  | n + 1, b, g, st, hr, hb, hA => by
    have hN := (sub_le hb).2.2.1
    refine (bk_91 R hh hb hA).bindR fun _ ⟨_, h1⟩ ↦ (v_x R hst hh h1).bindR fun _ ⟨_, h2⟩ ↦ (xors R hst hh 8 0 _ _ (by omega) h2).bindR fun _ ⟨_, h3⟩ ↦ (c19_next R hh h3).bindR fun _ ⟨_, h4⟩ ↦ ?_
    rcases h4 with ⟨h5, h4⟩ | h4
    · exact blocks R hst hh n (b + 1) _ _ (by omega) h5 h4
    · exact .done _ ⟨_, h4⟩

/-- **The segments of a ring.** -/
theorem segs (R : Rn tr rt k A D nB (Nx A D i) c m S) (hst : c.start ≤ h) (hh : h < c.stop) : ∀ (n d : Nat) (g : Nat → BitVec 64) (st : MachineState), 1024 ≤ d + n →
    At k A D nB (Nx A D i) c m S cS dT a (1024 * h + d) (Qs A D h i d 0 lD) noM g st →
    Eventually tr (fun st' ↦ ∃ g', At k A D nB (Nx A D i) c m S cZ dT a (1024 * h + 1024) (Qz A D h i) noM g' st') st
  | 0, d, g, st, hr, hA => by have := hA.p.1.q.2.lt; omega
  | n + 1, d, g, st, hr, hA => by
    have hn := seg_nums R hh hA.p.1.q.2
    have h1 := hn.pos
    have h2 := hn.le
    refine (s_c R hh hA).bindR fun _ ⟨_, h3⟩ ↦ (c_c0 R hh h3).bindR fun _ ⟨_, h4⟩ ↦ (c0_bk R hh h4).bindR fun _ ⟨_, h5⟩ ↦ (blocks R hst hh 16 0 _ _ (by omega) (by omega) h5).bindR fun _ ⟨_, h6⟩ ↦ ?_
    rcases h6 with ⟨-, h6⟩ | h6
    · exact segs R hst hh n (d + segL (rg D i)) _ _ (by omega) h6
    · exact .done _ ⟨_, h6⟩

/-! ## The stages -/

omit [Host] in
theorem ring_succ (D : Dat) (j : Nat) (hi : i < D.rings.length) : D.ring j (i + 1) = D.ring j i + (rg D i).val j := by
  rw [Dat.ring, Dat.ring, List.take_add_one, List.getElem?_eq_getElem hi, rg, List.getD_eq_getElem _ _ hi, List.map_append, List.sum_append]
  simp only [Option.toList_some, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]

omit [Host] in
theorem toBytes_add (x y : E) {o : Nat} (ho : o < 24) : (x + y).toBytes.getD o 0 = x.toBytes.getD o 0 ^^^ y.toBytes.getD o 0 := by
  rw [byte_toBytes _ ho, byte_toBytes _ ho, byte_toBytes _ ho, limb_add, byteOf_xor]

/-- **The stage before a ring, then the ring**, is the stage after it. -/
theorem grown_ring (R : Rn tr rt k A D nB N c m S) (hh : h < c.stop) (hi : i < D.rings.length) {d0 d1 d2 : DataMem} {e' : Nat}
    (h1 : (jobN A D nB (newAt D i)).Grown m S (1024 * h) (1024 * h + 1024) d0 d1) (h2 : (jobN A D nB (Nx A D i)).Grown m S (1024 * h) e' d1 d2)
    (he : e' = 1024 * h + 1024 ∨ e' = 1024 * h ∧ ∀ x < 1024, (rg D i).val (1024 * h + x) = 0) : (jobN A D nB (newAt D (i + 1))).Grown m S (1024 * h) (1024 * h + 1024) d0 d2 := by
  obtain ⟨a1, -, -, a4⟩ := nums R.h hh
  have hb := A.base.isLt
  refine ⟨fun j h3 h4 o ho ↦ ?_, fun p hp hp' ↦ ?_, fun q hq ↦ h2.kept q (h1.kept q hq)⟩
  · have ho : o < 24 := ho
    have e1 := h1.new j h3 h4 o ho
    have e1 : d1.get? (A.base + BitVec.ofNat 64 (24 * j + o)) = some (newAt D i d0 j o) := e1
    show d2.get? (A.base + BitVec.ofNat 64 (24 * j + o)) = some ((_ + D.ring j (i + 1)).toBytes.getD o 0)
    rw [ring_succ D j hi]
    rcases he with rfl | ⟨rfl, hz⟩
    · have e2 : d2.get? (A.base + BitVec.ofNat 64 (24 * j + o)) = some ((d1.get? (A.base + BitVec.ofNat 64 (24 * j + o))).getD 0 ^^^ ((rg D i).val j).toBytes.getD o 0) :=
        h2.new j h3 h4 o ho
      rw [e2, e1, ← add_assoc, toBytes_add _ _ ho]; rfl
    · have e0 := hz (j - 1024 * h) (by omega)
      rw [Nat.add_sub_cancel' h3] at e0
      rw [e0, add_zero]
      refine (h2.same _ (fun hs ↦ ?_) (by omega)).trans e1
      refine R.h.off _ (LibcWitness.scratch_scratchRet hs) (.inr ?_)
      show (A.base + BitVec.ofNat 64 (24 * j + o) - A.base).toNat < 24 * (1024 * nB)
      rw [toNat_add_ofNat_sub _ (by omega)]; omega
  · have hp' : ¬ (24 * (1024 * h) ≤ (p - A.base).toNat ∧ (p - A.base).toNat < 24 * (1024 * h + 1024)) := hp'
    refine (h2.same p hp ?_).trans (h1.same p hp hp')
    show ¬ (24 * (1024 * h) ≤ (p - A.base).toNat ∧ (p - A.base).toNat < 24 * e')
    rcases he with rfl | ⟨rfl, -⟩ <;> omega

/-- **Ring `i` of the block.** -/
theorem ring_run (R : Rn tr rt k A D nB (newAt D i) c m S) (hst : c.start ≤ h) (hh : h < c.stop)
    (hA : At k A D nB (newAt D i) c m S cY dT (1024 * h) (1024 * h + 1024) (Qy A D h i) noM g st) :
    Eventually tr (fun st' ↦ ∃ g', At k A D nB (newAt D (i + 1)) c m S cZ dT (1024 * h) (1024 * h + 1024) (Qz A D h i) noM g' st') st := by
  have a1 := (nums R.h hh).1
  have hi := hA.p.1.q.1.2
  have R' := R.to (newXor_ok (rg D i).val)
  have h0 := hA.to (N' := Nx A D i) hA.p.1.inv (Nat.le_refl _) (show 1024 * h ≤ 1024 * nB by omega) (ChunkJob.Grown.refl _ m S (1024 * h) st.data.dmem)
  have fin : ∀ {e' : Nat} {g' : Nat → BitVec 64} {st' : MachineState}, At k A D nB (Nx A D i) c m S cZ st.data.dmem (1024 * h) e' (Qz A D h i) noM g' st' →
      (e' = 1024 * h + 1024 ∨ e' = 1024 * h ∧ ∀ x < 1024, (rg D i).val (1024 * h + x) = 0) →
      At k A D nB (newAt D (i + 1)) c m S cZ dT (1024 * h) (1024 * h + 1024) (Qz A D h i) noM g' st' := fun h2 he ↦
    h2.to (inv_to hA.p.1.inv0) (by omega) (by omega) (grown_ring R hh hi hA.p.1.grown h2.p.1.grown he)
  refine (y_next R' hh h0).bindR fun _ ⟨_, h1⟩ ↦ ?_
  rcases h1 with ⟨hw, h1⟩ | h1
  · exact .done _ ⟨_, fin h1 (.inr ⟨rfl, fun x hx ↦ val_out (ring_shape R.h.inv.src hi) hw hx⟩)⟩
  · exact (b_s R' hh h1).bindR fun _ ⟨_, h2⟩ ↦ (segs R' hst hh 1024 0 _ _ (by omega) h2).monoR fun _ ⟨g', h3⟩ ↦ ⟨g', fin h3 (.inl rfl)⟩

/-- **The rings of a block**, from ring `i` on. -/
theorem rings (R : Rn tr rt k A D nB N c m S) (hst : c.start ≤ h) (hh : h < c.stop) : ∀ (n i : Nat) (g : Nat → BitVec 64) (st : MachineState), D.rings.length ≤ i + n →
    At k A D nB (newAt D i) c m S cY dT (1024 * h) (1024 * h + 1024) (Qy A D h i) noM g st →
    Eventually tr (fun st' ↦ ∃ g', At k A D nB (newAt D D.rings.length) c m S cN dT (1024 * h) (1024 * h + 1024) (Qh h) noM g' st') st
  | 0, i, g, st, hr, hA => by have := hA.p.1.q.1.2; omega
  | n + 1, i, g, st, hr, hA => (ring_run (R.to (newAt_ok i)) hst hh hA).bindR fun _ ⟨_, h1⟩ ↦ (z_next (R.to (newAt_ok (i + 1))) h1).bindR fun _ ⟨_, h2⟩ ↦ by
    rcases h2 with ⟨h3, h2⟩ | h2
    · rw [h3] at h2; exact .done _ ⟨_, h2⟩
    · exact rings R hst hh n (i + 1) _ _ (by omega) h2

end

end ProverX64V3Clmul.Whir.BasisTerms
