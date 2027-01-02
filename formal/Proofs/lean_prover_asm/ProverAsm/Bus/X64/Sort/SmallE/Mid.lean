module

public import ProverAsm.Bus.X64.Sort.SmallE.Right

/-!
# `small_sort_general<(usize, F192)>`: the presort's ends

`q2_step`: the second `sort4_stable`'s stores and the first group's maximum: each half's first four sorted in the
scratch (`ins_grp`); `s2_step`: below `8` elements, `v[0]` and `v[h]` to the scratch. Then the left half's insertion
from its presorted count, or, when a half has no more, the right half's or the merge.
-/

namespace ProverAsm.Bus.X64.Sort.SmallE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey ProverAsm.Bus.X64.Sort.SmallP
open ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure03
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List TE} {m0 : MachineData}

/-- The groups' elements in the halves' sources: the slice's from `0` and `h`. -/
theorem grp_ins (hpre : Pre rt S σ xs m0) (h8 : 8 ≤ xs.length) :
    InsE (srcL xs) (grpE xs 0 ++ (srcL xs).drop 4) 4 ∧ InsE (srcR xs) (grpE xs (hl xs) ++ (srcR xs).drop 4) 4 := by
  have hh : hl xs = xs.length / 2 := rfl
  have hsl := srcL_length hpre
  exact ⟨ins_grp (by omega) fun j hj => srcL_get (by omega), ins_grp (by rw [srcR_length]; omega) fun j _ => srcR_get⟩

/-- **The locals' ghost** of a presort cut that has them as region 5. -/
theorem loc5 {B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 B P g st) {sz : Nat} {gs : List Nat} (hrs : B.rs = rsS sz true gs)
    (hal : B.S.aliases.lookup (.ptr 0 (-1608)) = some (5, 0)) : g 18 = lc m0 :=
  loc_ghost hA (by rw [hrs]; rfl) (r := 5) (by rw [hrs]; rfl) hal

omit [Host] in
/-- **A presort leaf on the stack**: its writes the frame and ranges `rest` of the locals and the scratch, given as
offsets past the locals' base. -/
theorem pre_rest [Kraken.Labels] {E : Env} {h sz : Nat} (hh : 32 * h + sz ≤ 1544)
    (r3 : E.regions[3]? = some (sp m0, sz)) (r4 : E.regions[4]? = some (el (sp m0) h, sz))
    (r5 : E.regions[5]? = some (lc m0 + BitVec.ofNat 64 0, 64)) {a3 b3 b4 : Nat} (h3 : b3 ≤ sz)
    (h4 : b4 ≤ sz) :
    ∀ q ∈ [(3, a3, b3), (4, 0, b4), (5, 0, 64)], ∃ o n, E.regions[q.1]? = some (lc m0 + BitVec.ofNat 64 o, n) ∧
      o + q.2.2 ≤ 1608 ∧ (64 + 32 * (0 + 3) ≤ o + q.2.1 ∨ o + q.2.2 ≤ 64 + 32 * 0 ∨
        (o = 64 ∧ q.2.1 = a3 ∧ q.2.2 = b3) ∨ o = 64 + 32 * h) := by
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨64, _, by rw [r3, sp_lc], by dsimp only; omega, .inr (.inr (.inl ⟨rfl, rfl, rfl⟩))⟩
  · exact ⟨64 + 32 * h, _, by rw [r4, el_sp], by dsimp only; omega, .inr (.inr (.inr rfl))⟩
  · exact ⟨0, 64, r5, by dsimp only; omega, .inr (.inl (by dsimp only; omega))⟩

/-- **From the second `sort4_stable`**: both halves' first four sorted in the scratch; the left half's insertion from
`4`, or, at `8` elements, the merge, or the right half's insertion. -/
theorem q2_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 q2 (PQ2 rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 2 g st.data) st := by
  obtain ⟨⟨⟨hdf, hinv⟩, hv, h8⟩, hsc3, h28, h29, h27, h26, h30⟩ := hA.p
  have hlb := len_bound hpre
  have hh : hl xs = xs.length / 2 := rfl
  have h32 := hpre.2
  obtain ⟨e4, e5, e17, e19, e20, e21⟩ := s_ghosts hpre hA (rest := [(18, 64)] ++ [26, 27, 28, 29, 30].map (·, 32))
    rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have g18 : g 18 = lc m0 := loc5 hA (gs := [26, 27, 28, 29, 30]) rfl (by decide +kernel)
  let E := q2.envAt k g st.data
  obtain ⟨hr4, -, hA0, -, -, -, -, -, hE2, hE3, hE4⟩ := env_s (k := k) (d := st.data)
    (rest := [(18, 64)] ++ [26, 27, 28, 29, 30].map (·, 32)) (B := q2) rfl e4 e5 e17 e19 e20 e21
  have hrA : ∀ r, E.regions[r]? = (q2.rs[r]?).map fun (p : Nat × Nat) => (g p.1, p.2) := Cut.regions_get q2.toCut g
  obtain ⟨l1, l2, l3, l4⟩ := s4_lt (ltE xs) 0
  obtain ⟨m1, m2, m3, m4⟩ := s4_lt (ltE xs) (hl xs)
  have hE5 : E.regions[5]? = some (lc m0 + BitVec.ofNat 64 0, 64) := by
    rw [hrA]; show some (g 18, 64) = _; rw [g18, ofNat0]
  have hr6 : E.regions[6]? = some (el (reg m0 .rdi) (s4 (ltE xs) (hl xs)).2.2.1, 32) := by
    rw [hrA]; show some (g 26, 32) = _; rw [h26]
  have hr7 : E.regions[7]? = some (el (reg m0 .rdi) (s4 (ltE xs) (hl xs)).2.1, 32) := by
    rw [hrA]; show some (g 27, 32) = _; rw [h27]
  have hr8 : E.regions[8]? = some (el (reg m0 .rdi) (s4 (ltE xs) 0).2.2.2, 32) := by
    rw [hrA]; show some (g 28, 32) = _; rw [h28]
  have hr9 : E.regions[9]? = some (el (reg m0 .rdi) (s4 (ltE xs) (hl xs)).1, 32) := by
    rw [hrA]; show some (g 29, 32) = _; rw [h29]
  have hr10 : E.regions[10]? = some (el (reg m0 .rdi) (s4 (ltE xs) (hl xs)).2.2.2, 32) := by
    rw [hrA]; show some (g 30, 32) = _; rw [h30]
  have key : ∀ {r i : Nat}, E.regions[r]? = some (el (reg m0 .rdi) i, 32) → i < xs.length →
      E.load r 0 8 = kb ueKey xs i := fun hr hi => load_key (K := ueKey) hr hv hi (by rw [Nat.add_zero, ofNat0])
  have hc5 : c5r.eval E = ltE xs (s4 (ltE xs) (hl xs)).2.2.1 (s4 (ltE xs) (hl xs)).2.1 :=
    ev_cmpk hv (by omega) (by omega) (key hr6 (by omega)) (key hr7 (by omega))
  have elx : ∀ {r i : Nat}, E.regions[r]? = some (el (reg m0 .rdi) i, 32) → i < xs.length →
      UsizeEAt E.mem0 (E.base r + BitVec.ofNat 64 0) (xs.getD i default) :=
    fun hr hi => by rw [Env.base_eq hr]; exact elem_at hv hi
  have hite : ∀ r1 r2, ∀ w, 8 * w < 32 → (iteW c5r r1 r2 w).eval E =
      E.load (if c5r.eval E then r1 else r2) (8 * w) 8 := fun r1 r2 w _ => ev_iteLoad c5r r1 r2 (8 * w)
  have hrs := pre_rest (m0 := m0) (h := hl xs) (by omega) hE3 hE4 hE5 (a3 := 96) (b3 := 128) (b4 := 128) (by omega)
    (by omega)
  -- the leaves' memory
  have mem : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data →
      writesWithin Sy (frD ++ [(3, 96, 128), (4, 0, 128), (5, 0, 64)]) = true →
      (cpE Sy 3 96 (ldW 8) && cpE Sy 4 0 (ldW 9) && cpE Sy 4 32 (iteW c5r 6 7) && cpE Sy 4 64 (iteW c5r 7 6) &&
        cpE Sy 4 96 (ldW 10)) = true →
      LeftDone rt σ xs m0 3 4 (grpE xs 0 ++ (srcL xs).drop 4) (grpE xs (hl xs) ++ (srcR xs).drop 4) st'.data := by
    intro Sy st' hm hw hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨⟨⟨cm, c0⟩, c1⟩, c2⟩, c3⟩ := hc
    obtain ⟨hb, hv', hso, -⟩ := lc_leaf hpre hSt hA rfl hm (fun q hq => by
      obtain ⟨o, n, h, h', -⟩ := hrs q hq; exact ⟨o, n, h, h'⟩) hw hdf hinv hv
    -- the first group
    have hk3 : EAt st'.data (el (sp m0) 0) ((grpE xs 0).take 3) :=
      sc_keep hpre hSt hA0 (by rw [List.length_take, grp_length]; omega) (fun q hq => by
        obtain ⟨o, n, h, h', hd⟩ := hrs q hq
        refine ⟨o, n, h, h', ?_⟩
        rw [List.length_take, grp_length]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> dsimp only at hd ⊢ <;> omega) hso (by rw [el0]; exact hsc3)
    have hmax : UsizeEAt st'.data.dmem (el (sp m0) 3) (xs.getD (s4 (ltE xs) 0).2.2.2 default) :=
      put_at hm hE3 cm (by omega) (fun w _ => rfl) (elx hr8 (by omega))
    have hgl : EAt st'.data (el (sp m0) 0) (grpE xs 0) := by
      rw [show grpE xs 0 = (grpE xs 0).take 3 ++ [xs.getD (s4 (ltE xs) 0).2.2.2 default] by rw [grp_s4]; rfl]
      exact eat_append hk3 (eat_single (by rw [List.length_take, grp_length, el_add]; exact hmax))
    -- the second group
    have put4 : ∀ {o : Nat} {src : Nat → Sym} {r' : Nat} {x : TE}, cpE Sy 4 o src = true → o + 32 ≤ 128 →
        (∀ w, 8 * w < 32 → (src w).eval E = E.load r' (8 * w) 8) →
        UsizeEAt E.mem0 (E.base r' + BitVec.ofNat 64 0) x →
        UsizeEAt st'.data.dmem (el (sp m0) (hl xs) + BitVec.ofNat 64 o) x :=
      fun hc ho hs hx => put_at hm hE4 hc ho hs hx
    have hgr : EAt st'.data (el (sp m0) (hl xs)) (grpE xs (hl xs)) := by
      rw [grp_s4]
      dsimp only
      intro j hj
      simp only [List.length_cons, List.length_nil] at hj
      match j, hj with
      | 0, _ => exact put4 c0 (by omega) (fun w _ => rfl) (elx hr9 (by omega))
      | 1, _ =>
        refine put4 c1 (by omega) (hite 6 7) ?_
        rw [hc5]
        cases ltE xs (s4 (ltE xs) (hl xs)).2.2.1 (s4 (ltE xs) (hl xs)).2.1 <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
        · exact elx hr7 (by omega)
        · exact elx hr6 (by omega)
      | 2, _ =>
        refine put4 c2 (by omega) (hite 7 6) ?_
        rw [hc5]
        cases ltE xs (s4 (ltE xs) (hl xs)).2.2.1 (s4 (ltE xs) (hl xs)).2.1 <;>
          simp only [Bool.false_eq_true, ↓reduceIte]
        · exact elx hr6 (by omega)
        · exact elx hr7 (by omega)
      | 3, _ => exact put4 c3 (by omega) (fun w _ => rfl) (elx hr10 (by omega))
    obtain ⟨iL, iR⟩ := grp_ins hpre h8
    have tL : (grpE xs 0 ++ (srcL xs).drop 4).take (3 + 1) = grpE xs 0 := List.take_left' (grp_length _ _ _)
    have tR : (grpE xs (hl xs) ++ (srcR xs).drop 4).take 4 = grpE xs (hl xs) := List.take_left' (grp_length _ _ _)
    exact ⟨hb, hv', iL, by rw [tL]; exact hgl, by omega, .inl ⟨rfl, h8⟩, Nat.le_refl _, iR, by rw [tR]; exact hgr⟩
  have hrest : ∀ a, InLim E [(3, 0, 128), (4, 0, 128), (5, 0, 64)] a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a :=
    fun a h => .inl (rest_lc hpre hSt (fun q hq => by
      obtain ⟨o, n, h, h', -⟩ := pre_rest (m0 := m0) (h := hl xs) (by omega) hE3 hE4 hE5 (a3 := 0) (b3 := 128)
        (b4 := 128) (by omega) (by omega) q hq
      exact ⟨o, n, h, h'⟩) a h)
  have hh4 : (Sym.bin .shr .W64 (.var 4) (.lit 1)).eval E = BitVec.ofNat 64 (xs.length / 2) := ev_hS hr4 (by omega)
  have hnh : (Sym.bin .sub .W64 (.var 4) (.bin .shr .W64 (.var 4) (.lit 1))).eval E =
      BitVec.ofNat 64 (xs.length - xs.length / 2) := ev_nh hr4 (by omega)
  have hw := wwQ2
  simp only [Bool.and_eq_true] at hw
  obtain ⟨⟨w0, w1⟩, w2⟩ := hw
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQ2 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `8` elements: the merge
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [ev_not, c_lt4 hnh (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at c1
    rw [ev_not, c_lt4 hh4 (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at c2
    have hD := mem hm w0 cQ20
    exact .done _ (outL_mg hpre hSt hA rfl rfl hm hpc okQ2Mg rQ20 hrest g18 hD (by omega) (by omega) (by decide))
  · -- the right half's insertion from `4`
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [ev_not, c_lt4 hnh (by omega), Bool.not_eq_false', decide_eq_true_eq] at c1
    rw [ev_not, c_lt4 hh4 (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at c2
    have hD := mem hm w1 cQ21
    obtain ⟨g', hA'⟩ := left_to_ra hpre hSt hA rfl rfl hm hpc okQ2Ra rQ21 hrest g18 rfl rfl hD (by omega) (by omega)
    exact .done _ (Next.to 7 hA' (μ_rank (n' := 7) (n := 2) (by decide) _ _ _ _))
  · -- more of the left half: its insertion from `4`
    have c1 := hc.1
    dsimp only at c1
    rw [ev_not, c_lt4 hh4 (by omega), Bool.not_eq_false', decide_eq_true_eq] at c1
    have hD := mem hm w2 cQ22
    obtain ⟨g', hA', -⟩ := left_to_la hpre hSt hA rfl rfl hm hpc okQ2La rQ22 hrest g18 rfl rfl rfl hD (by omega)
    exact .done _ (Next.to 4 hA' (μ_rank (n' := 4) (n := 2) (by decide) _ _ _ _))

/-- **From below `8` elements**: `v[0]` and `v[h]` to the scratch; the left half's insertion from `1`, or, at `2`
elements, the merge, or the right half's insertion. -/
theorem s2_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 s2 (PS2 rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 3 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, hv, h2, h8⟩ := hA.p
  have hlb := len_bound hpre
  have hh : hl xs = xs.length / 2 := rfl
  have h32 := hpre.2
  have hsl := srcL_length hpre
  obtain ⟨e4, e5, e17, e19, e20, e21⟩ := s_ghosts hpre hA (rest := [(18, 64)]) rfl (by decide +kernel)
    (by decide +kernel) (by decide +kernel)
  have g18 : g 18 = lc m0 := loc5 hA (gs := []) rfl (by decide +kernel)
  let E := s2.envAt k g st.data
  obtain ⟨hr4, -, hA0, -, -, -, -, hE1, hE2, hE3, hE4⟩ :=
    env_s (k := k) (d := st.data) (rest := [(18, 64)]) (B := s2) rfl e4 e5 e17 e19 e20 e21
  have hE5 : E.regions[5]? = some (lc m0 + BitVec.ofNat 64 0, 64) := by
    have h : E.regions[5]? = (s2.rs[5]?).map fun (p : Nat × Nat) => (g p.1, p.2) := Cut.regions_get s2.toCut g 5
    rw [h]; show some (g 18, 64) = _; rw [g18, ofNat0]
  have elx : ∀ {r i : Nat}, E.regions[r]? = some (el (reg m0 .rdi) i, 32 * 1) → i < xs.length →
      UsizeEAt E.mem0 (E.base r + BitVec.ofNat 64 0) (xs.getD i default) :=
    fun hr hi => by rw [Env.base_eq hr]; exact elem_at hv hi
  have mem : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limS 1) = true →
      (cpE Sy 3 0 (ldW 1) && cpE Sy 4 0 (ldW 2)) = true → LeftDone rt σ xs m0 0 1 (srcL xs) (srcR xs) st'.data := by
    intro Sy st' hm hw hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨c0, c1⟩ := hc
    obtain ⟨hb, hv', -, -⟩ := lc_leaf hpre hSt hA rfl hm (fun q hq => by
      obtain ⟨o, n, h, h', -⟩ := pre_rest (m0 := m0) (h := hl xs) (by omega) hE3 hE4 hE5 (a3 := 0) (b3 := 32)
        (b4 := 32) (by omega) (by omega) q hq
      exact ⟨o, n, h, h'⟩) hw hdf hinv hv
    have p0 := put_at hm hE3 c0 (by omega) (fun w _ => rfl) (elx hE1 (by omega))
    have p1 := put_at hm hE4 c1 (by omega) (fun w _ => rfl) (elx hE2 (by omega))
    rw [ofNat0] at p0 p1
    refine ⟨hb, hv', ins_one, ?_, by omega, .inr ⟨rfl, h2, h8⟩, Nat.le_refl _, ins_one, ?_⟩
    · rw [take_one (by omega), srcL_get (by omega), el0]
      exact eat_single p0
    · rw [take_one (by rw [srcR_length]; omega), srcR_get, Nat.add_zero]
      exact eat_single p1
  have hrest : ∀ a, InLim E [(3, 0, 32), (4, 0, 32), (5, 0, 64)] a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a :=
    fun a h => .inl (rest_lc hpre hSt (fun q hq => by
      obtain ⟨o, n, h, h', -⟩ := pre_rest (m0 := m0) (h := hl xs) (by omega) hE3 hE4 hE5 (a3 := 0) (b3 := 32)
        (b4 := 32) (by omega) (by omega) q hq
      exact ⟨o, n, h, h'⟩) a h)
  have hh4 : (Sym.bin .shr .W64 (.var 4) (.lit 1)).eval E = BitVec.ofNat 64 (xs.length / 2) := ev_hS hr4 (by omega)
  have hnh : (Sym.bin .sub .W64 (.var 4) (.bin .shr .W64 (.var 4) (.lit 1))).eval E =
      BitVec.ofNat 64 (xs.length - xs.length / 2) := ev_nh hr4 (by omega)
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wS2 ⟨trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `2` elements: the merge
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [ev_not, c_lt1 hnh (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at c1
    rw [ev_not, c_lt1 hh4 (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at c2
    have hD := mem hm (ww_edge okS2Mg) cS20
    exact .done _ (outL_mg hpre hSt hA rfl rfl hm hpc okS2Mg rS20 hrest g18 hD (by omega) (by omega) (by decide))
  · -- the right half's insertion from `1`
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [ev_not, c_lt1 hnh (by omega), Bool.not_eq_false', decide_eq_true_eq] at c1
    rw [ev_not, c_lt1 hh4 (by omega), Bool.not_eq_true', decide_eq_false_iff_not] at c2
    have hD := mem hm (ww_edge okS2Ra) cS21
    obtain ⟨g', hA'⟩ := left_to_ra hpre hSt hA rfl rfl hm hpc okS2Ra rS21 hrest g18 rfl rfl hD (by omega) (by omega)
    exact .done _ (Next.to 7 hA' (μ_rank (n' := 7) (n := 3) (by decide) _ _ _ _))
  · -- the left half's insertion from `1`
    have c1 := hc.1
    dsimp only at c1
    rw [ev_not, c_lt1 hh4 (by omega), Bool.not_eq_false', decide_eq_true_eq] at c1
    have hD := mem hm (ww_edge okS2La) cS22
    obtain ⟨g', hA', -⟩ := left_to_la hpre hSt hA rfl rfl hm hpc okS2La rS22 hrest g18 rfl rfl rfl hD (by omega)
    exact .done _ (Next.to 4 hA' (μ_rank (n' := 4) (n := 3) (by decide) _ _ _ _))

end

end

end ProverAsm.Bus.X64.Sort.SmallE
