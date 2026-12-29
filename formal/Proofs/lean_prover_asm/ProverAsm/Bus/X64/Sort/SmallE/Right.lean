module

public import ProverAsm.Bus.X64.Sort.SmallE.Left

/-!
# `small_sort_general<(usize, F192)>`: the right half's insertion

`ra_step`, `rb_step`, `rz_step`: the left half's steps (`SmallE.Left`) for the right half, from the scratch's `[h]`,
the left half sorted; after the last element, the merge.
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

/-! ## The exits after a step -/

/-- **The right half sorted: to the merge.** -/
theorem outR_mg (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + mg.i))
    (hok : edgeOk2 (σMg Sy) A mg 1 Sy (frD ++ rest) = true) (hr : toMg Sy (.var 42) (subL (.var 42) 32) = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a)
    (g18 : g 18 = lc m0) (g42 : g 42 = el (sp m0) (hl xs)) {i : Nat} {L SL : List TE}
    (hD : RightDone rt σ xs m0 i L SL st'.data) (hi1 : 1 ≤ i) (hend : i + 1 = xs.length - hl xs) {n : Nat}
    (hn : 1 < rank n) : Next k S rt σ xs m0 n g st.data st' := by
  have hi := hD.hi
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨hRp, hRs, hRsc⟩ := hD.sorted hend
  have v42 : (Sym.var 42).eval (A.envAt k g st.data) = el (sp m0) (hl xs) := g42
  obtain ⟨g', hA'⟩ := to_mg hpre hSt hA hA0 hdA hm hpc hok hr hrest g18 v42
    (by rw [ev_subL, v42, sub32_add]) (by omega) hD.base hD.v hD.slp hD.sls hRp hRs hD.sl hRsc
  exact Next.to 10 hA' (μ_rank (n' := 10) (n := n) hn _ _ _ _)

/-- **To the right half's next element.** -/
theorem outR_ra (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} {rest : List (Nat × Nat × Nat)}
    (hA : AtP k S xs m0 A P g st) (hA0 : A.rs[0]? = some fr) (hdA : A.dirty = frD)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + ra.i))
    (hok : edgeOk2 (σRa Sy) A ra 1 Sy (frD ++ rest) = true)
    (hr : toRa Sy (addL (.var 32) 1) (addF 32 (.var 33)) (.var 41) (.var 42) = true)
    (hrest : ∀ a, InLim (A.envAt k g st.data) rest a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a)
    (g18 : g 18 = lc m0) {i : Nat} {L SL : List TE} (g32 : g 32 = BitVec.ofNat 64 i)
    (g33 : g 33 = BitVec.ofNat 64 (32 * i)) (g41 : g 41 = el (reg m0 .rdi) (hl xs)) (g42 : g 42 = el (sp m0) (hl xs))
    (hD : RightDone rt σ xs m0 i L SL st'.data) (hnx : i + 1 < xs.length - hl xs) {n : Nat} (hn : rank n = 3)
    (hin : (64 - i) * 2048 ≤ inner n g) : Next k S rt σ xs m0 n g st.data st' := by
  have h32 := hpre.2
  obtain ⟨g', hA', h32'⟩ := right_to_ra hpre hSt hA hA0 hdA hm hpc hok hr hrest g18 g32 g33 g41 g42 hD hnx
  refine Next.to 7 hA' (μ_inner (n := n) (n' := 7) (hn.symm ▸ rfl) ?_ _ _)
  show (64 - min 64 (g' 32).toNat) * 2048 + 2000 < inner n g
  rw [h32', toNat_small (show i + 1 < 2 ^ 64 by omega)]
  omega

/-! ## The head -/

/-- **From the right half's head of step `i`**: not below the scratch's `[h + i - 1]`, `v[h + i]` to `[h + i]` and the
next element or the merge; else `[h + i - 1]` to `[h + i]`, `tmp = v[h + i]`, and the hole at `i - 1`. -/
theorem ra_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 ra (PRa rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 7 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, hv, ⟨i, L, hi1, hil, hI, hsc, g32, g33, g34, g35⟩, ⟨SL, hSLp, hSLs, hSL, g41, g42⟩⟩ := hA.p
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  rw [srcR_length] at hil
  obtain ⟨e4, e5⟩ := fixed45 hpre hA
  have g18 : g 18 = lc m0 := loc_ghost hA rfl (r := 1) rfl (by decide +kernel)
  let E := ra.envAt k g st.data
  have h0 := env0 hA (A := ra) rfl (d := st.data)
  obtain ⟨-, r2, r3⟩ := head_regs (k := k) (g' := g) (d := st.data) (B := ra) rfl
  rw [g34] at r2
  rw [g35] at r3
  have r1 := loc1 (k := k) (A := ra) (g := g) (d := st.data) rfl g18
  have hLl : L.length = xs.length - hl xs := hI.1.trans srcR_length
  have hLi : (L.take i).length = i := by simp only [List.length_take, hLl]; omega
  have hSLl : SL.length = hl xs := by rw [hSLp.length_eq, srcL_length hpre]
  have hSL0 : EAt st.data (el (sp m0) 0) SL := by rw [el0]; exact hSL
  -- the keys: `v[h + i]`'s and the scratch's `[h + i - 1]`
  have hxi : xs.getD (hl xs + i) default = L.getD i default := by
    rw [ins_get hI (by rw [srcR_length]; omega), srcR_get]
  have k2 : E.load 2 0 8 = BitVec.ofNat 64 (L.getD i default).1 := by
    rw [load_key (K := ueKey) (xs := xs) (i := hl xs + i) r2 hv (by omega) (by rw [Nat.add_zero, ofNat0]), kb_eq, hxi]
  have k3 : E.load 3 0 8 = BitVec.ofNat 64 (L.getD (i - 1) default).1 := by
    rw [load_key (K := ueKey) (xs := L.take i) r3 hsc (i := i - 1) (by omega)
      (by rw [Nat.add_zero, ofNat0, el_add, show hl xs + (i - 1) = hl xs + i - 1 by omega]), kb_eq,
      getD_take (by omega)]
  have hti : (L.getD i default).1 < 2 ^ 64 := by
    rw [← hxi]; exact kw_lt (K := ueKey) hv (by omega)
  have htp : (L.getD (i - 1) default).1 < 2 ^ 64 := by
    rw [← getD_take (n := i) (by omega)]; exact kw_lt (K := ueKey) hsc (by omega)
  have ck := c_key (E := E) k2 k3 hti htp
  have hr32 : E.vars 32 = BitVec.ofNat 64 i := g32
  have hr33 : E.vars 33 = BitVec.ofNat 64 (32 * i) := g33
  have hr4 : E.vars 4 = BitVec.ofNat 64 xs.length := e4
  -- the leaf's writes: the locals and the scratch's `[h + i]`
  have hrs : ∀ q ∈ [(1, 0, 64), (3, 32, 32 + 32)], ∃ o n, E.regions[q.1]? = some (lc m0 + BitVec.ofNat 64 o, n) ∧
      o + q.2.2 ≤ 1608 ∧ (64 + 32 * (hl xs + i) ≤ o + q.2.1 ∨ o + q.2.2 ≤ 64 + 32 * hl xs) := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, 64, r1, by dsimp only; omega, .inr (by dsimp only; omega)⟩
    · exact ⟨64 + 32 * (hl xs + i - 1), 64, by rw [r3, el_sp], by dsimp only; omega, .inl (by dsimp only; omega)⟩
  have hrsL : ∀ q ∈ [(1, 0, 64), (3, 32, 32 + 32)], ∃ o n, E.regions[q.1]? = some (lc m0 + BitVec.ofNat 64 o, n) ∧
      o + q.2.2 ≤ 1608 ∧ (64 + 32 * (0 + SL.length) ≤ o + q.2.1 ∨ o + q.2.2 ≤ 64 + 32 * 0) := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact ⟨0, 64, r1, by dsimp only; omega, .inr (by dsimp only; omega)⟩
    · exact ⟨64 + 32 * (hl xs + i - 1), 64, by rw [r3, el_sp], by dsimp only; omega, .inl (by dsimp only; omega)⟩
  have hrestL : ∀ a, InLim E [(1, 0, 64), (3, 0, 64)] a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a :=
    fun a h => .inl (rest_lc hpre hSt (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact ⟨0, 64, r1, by dsimp only; omega⟩
      · exact ⟨64 + 32 * (hl xs + i - 1), 64, by rw [r3, el_sp], by dsimp only; omega⟩) a h)
  have leaf : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limI 3 32) = true →
      Base rt σ st'.data ∧ EAt st'.data (reg m0 .rdi) xs ∧
        SameOutside st.data.dmem st'.data.dmem (InLim E (limI 3 32)) :=
    fun hm hw => let h := lc_leaf hpre hSt hA rfl hm (fun q hq => by
      obtain ⟨o, n, h, h', -⟩ := hrs q hq; exact ⟨o, n, h, h'⟩) hw hdf hinv hv
    ⟨h.1, h.2.1, h.2.2.1⟩
  have ea : el (sp m0) (hl xs + i - 1) + BitVec.ofNat 64 32 = el (sp m0) (hl xs + (L.take i).length) := by
    rw [el_succ, hLi, Nat.sub_add_cancel (by omega)]
  have hx2 : UsizeEAt E.mem0 (E.base 2 + BitVec.ofNat 64 0) (L.getD i default) := by
    rw [Env.base_eq r2, ← hxi]; exact elem_at hv (by omega)
  have done : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limI 3 32) = true →
      cpE Sy 3 32 (ldW 2) = true → (L.getD (i - 1) default).1 ≤ (L.getD i default).1 →
      RightDone rt σ xs m0 i L SL st'.data := by
    intro Sy st' hm hw hcp hle
    obtain ⟨hb, hv', hso⟩ := leaf hm hw
    have hput := put_at hm r3 hcp (by omega) (fun w _ => rfl) hx2
    rw [ea] at hput
    have hsc' := sc_snoc hpre hSt h0 (by rw [hLi]; omega) (by rw [hLi]; exact hrs) hso hsc hput
    rw [getD_eq (by omega), ← List.take_succ_eq_append_getElem (by omega)] at hsc'
    have hSL' := sc_keep hpre hSt h0 (by omega) hrsL hso hSL0
    rw [el0] at hSL'
    refine ⟨hb, hv', ?_, hsc', by omega, hSLp, hSLs, hSL'⟩
    have := ins_step (src := srcR xs) (h := i) (by rw [srcR_length]; omega) hI (Nat.le_refl i) (fun _ => hle)
      (fun r h1 h2 => by omega)
    rwa [holeAt_self (by omega)] at this
  have hx3 : UsizeEAt E.mem0 (E.base 3 + BitVec.ofNat 64 0) (L.getD (i - 1) default) := by
    have := hsc (i - 1) (by omega)
    rw [List.getElem_take, ← getD_eq (by omega)] at this
    have e : off (el (sp m0) (hl xs)) (32 * (i - 1)) = el (sp m0) (hl xs + i - 1) := by
      show el (sp m0) (hl xs) + BitVec.ofNat 64 (32 * (i - 1)) = _
      rw [el_add, show hl xs + (i - 1) = hl xs + i - 1 by omega]
    rw [Env.base_eq r3, ofNat0, ← e]
    exact this
  have hole : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limI 3 32) = true →
      cpE Sy 3 32 (ldW 3) = true → (L.getD i default).1 < (L.getD (i - 1) default).1 →
      RightHole rt σ xs m0 i i L SL st'.data := by
    intro Sy st' hm hw hcp hlt
    obtain ⟨hb, hv', hso⟩ := leaf hm hw
    have hput := put_at hm r3 hcp (by omega) (fun w _ => rfl) hx3
    rw [ea] at hput
    have hsc' := sc_snoc hpre hSt h0 (by rw [hLi]; omega) (by rw [hLi]; exact hrs) hso hsc hput
    rw [← holeAt_first hi1 (by omega)] at hsc'
    have hSL' := sc_keep hpre hSt h0 (by omega) hrsL hso hSL0
    rw [el0] at hSL'
    exact ⟨hb, hv', hI, hi1, hil, hi1, Nat.le_refl i, hsc', fun r h1 h2 => by
      obtain rfl : r = i - 1 := by omega
      exact hlt, hSLp, hSLs, hSL'⟩
  have hg32 : (g 32).toNat = i := by rw [g32, toNat_small (by omega)]
  have hw := wwRa
  simp only [Bool.and_eq_true] at hw
  obtain ⟨⟨w0, w1⟩, w2⟩ := hw
  obtain ⟨⟨b32, b33, b41, b42, b36, b37, b35⟩, ⟨z32, z33, z41, z42, z37, z35⟩⟩ := gRh (E := E) rRa2
  have e37 : (Sym.load 2 0 8).eval E = BitVec.ofNat 64 (L.getD i default).1 := k2
  have v42 : (Sym.var 42).eval E = el (sp m0) (hl xs) := g42
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRa
    ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the last element: the merge
    have c2 := hc.1
    dsimp only at c2
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_endR hr32 hr4 (by omega) (by omega), decide_eq_true_eq] at c2
    rw [ck, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    have hD := done hm w0 cRa0 (by omega)
    exact .done _ (outR_mg hpre hSt hA rfl rfl hm hpc okRaMg rRa0 hrestL g18 g42 hD hi1 (by omega) (by decide))
  · -- the next element
    have c2 := hc.1
    dsimp only at c2
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_endR hr32 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c2
    rw [ck, Bool.not_eq_true', decide_eq_false_iff_not] at c3
    have hD := done hm w1 cRa1 (by omega)
    exact .done _ (outR_ra hpre hSt hA rfl rfl hm hpc okRaRa rRa1 hrestL g18 g32 g33 g41 g42 hD (by omega) rfl
      (by
        show _ ≤ (64 - min 64 (g 32).toNat) * 2048 + 2000
        rw [hg32]; omega))
  · -- below, `i = 1`: the hole at `0`
    have c1 := hc.1
    dsimp only at c1
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_one hr33 (by omega), decide_eq_true_eq] at c1
    rw [ck, Bool.not_eq_false', decide_eq_true_eq] at c3
    have hH := hole hm w2 cRa2 c3
    subst c1
    have f37 : gOf (σRz wRa.S2 ++ σTmp 2) E 37 = BitVec.ofNat 64 (L.getD 1 default).1 := z37.trans e37
    have ftmp : TmpIs (gOf (σRz wRa.S2 ++ σTmp 2) E) (L.getD 1 default) := tmp_of (r := 2) (fun w hw => by
      rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl
      · exact z37
      all_goals rfl) hx2
    have f35 : gOf (σRz wRa.S2 ++ σTmp 2) E 35 = el (sp m0) (hl xs + (1 - 2)) := z35.trans v42
    have hA' := right_to_hole (B := rz) (P' := PRz rt σ xs m0) hpre hSt hA rfl rfl hm hpc okRaRz rfl rfl rfl rfl
      hrestL hH rfl g18 (z32.trans g32) (z33.trans g33) (z41.trans g41) (z42.trans g42) f37 ftmp f35
      (fun h => absurd rfl h) (by decide) (by omega)
      (al_rz (h := hl xs) (regs0 rfl ((show gOf (σRz wRa.S2 ++ σTmp 2) E 17 = g 17 from rfl).trans (base17 hA)))
        (z42.trans g42) ((Env.base_eq (hole_regs (B := rz) rfl).1).trans g18)
        ((Env.base_eq (hole_regs (B := rz) rfl).2).trans f35)) fun _ h => h
    exact .done _ (Next.to 9 hA' (μ_inner (n := 7) (n' := 9) rfl
      (by
        show (64 - min 64 (gOf (σRz wRa.S2 ++ σTmp 2) E 32).toNat) * 2048 <
          (64 - min 64 (g 32).toNat) * 2048 + 2000
        have e1 : (gOf (σRz wRa.S2 ++ σTmp 2) E 32).toNat = (g 32).toNat :=
          congrArg BitVec.toNat (show gOf (σRz wRa.S2 ++ σTmp 2) E 32 = g 32 from z32)
        omega) _ _))
  · -- below: the hole at `i - 1`
    have c1 := hc.1
    dsimp only at c1
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_one hr33 (by omega), decide_eq_false_iff_not] at c1
    rw [ck, Bool.not_eq_false', decide_eq_true_eq] at c3
    have hH := hole hm w2 cRa2 c3
    have f37 : gOf (σRb wRa.S2 ++ σTmp 2) E 37 = BitVec.ofNat 64 (L.getD i default).1 := b37.trans e37
    have ftmp : TmpIs (gOf (σRb wRa.S2 ++ σTmp 2) E) (L.getD i default) := tmp_of (r := 2) (fun w hw => by
      rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl
      · exact b37
      all_goals rfl) hx2
    have f36 : gOf (σRb wRa.S2 ++ σTmp 2) E 36 = BitVec.ofNat 64 (32 * i) := b36.trans hr33
    have f35 : gOf (σRb wRa.S2 ++ σTmp 2) E 35 = el (sp m0) (hl xs + (i - 2)) := by
      refine b35.trans ?_
      rw [ev_subL, ev_addS, v42, ev_var, hr33, el_add, el_pred2 _ (by omega)]
      congr 1; omega
    have hA' := right_to_hole (B := rb) (P' := PRb rt σ xs m0) (p := i) hpre hSt hA rfl rfl hm hpc okRaRb rfl rfl rfl
      rfl hrestL hH rfl g18 (b32.trans g32) (b33.trans g33) (b41.trans g41) (b42.trans g42) f37 ftmp f35
      (fun _ => f36) (by decide) (by omega)
      (al_rb (by omega) (regs0 rfl ((show gOf (σRb wRa.S2 ++ σTmp 2) E 17 = g 17 from rfl).trans (base17 hA)))
        (b42.trans g42) f36 ((Env.base_eq (hole_regs (B := rb) rfl).1).trans g18)
        ((Env.base_eq (hole_regs (B := rb) rfl).2).trans f35))
      fun _ ⟨a, b, c, d⟩ => ⟨a, b, ⟨i, by omega, c⟩, d⟩
    exact .done _ (Next.to 8 hA' (μ_inner (n := 7) (n' := 8) rfl
      (by
        show (64 - min 64 (gOf (σRb wRa.S2 ++ σTmp 2) E 32).toNat) * 2048 +
            min 1999 (gOf (σRb wRa.S2 ++ σTmp 2) E 36).toNat < (64 - min 64 (g 32).toNat) * 2048 + 2000
        have e1 : (gOf (σRb wRa.S2 ++ σTmp 2) E 32).toNat = (g 32).toNat :=
          congrArg BitVec.toNat (show gOf (σRb wRa.S2 ++ σTmp 2) E 32 = g 32 from b32)
        omega) _ _))

/-! ## The inner loop and the hole at `0` -/

/-- **From the right half's inner loop**, the hole at `p - 1 ≥ 1`. -/
theorem rb_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 rb (PRb rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 8 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, hv, ⟨p, hp2, i, L, hi1, hil, hI, hp1, hpi, hsc, g32, g33, g37, gtmp, g35, g36, hlt⟩,
    ⟨SL, hSLp, hSLs, hSL, g41, g42⟩⟩ := hA.p
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  rw [srcR_length] at hil
  obtain ⟨e4, -⟩ := fixed45 hpre hA
  have hLl : L.length = xs.length - hl xs := hI.1.trans srcR_length
  have hSLl : SL.length = hl xs := by rw [hSLp.length_eq, srcL_length hpre]
  have hSL0 : EAt st.data (el (sp m0) 0) SL := by rw [el0]; exact hSL
  have g18 : g 18 = lc m0 := loc_ghost hA rfl (r := 1) rfl (by decide +kernel)
  let E := rb.envAt k g st.data
  have h0 := env0 hA (A := rb) rfl (d := st.data)
  have r1 := loc1 (k := k) (A := rb) (g := g) (d := st.data) rfl g18
  obtain ⟨-, r2⟩ := hole_regs (k := k) (g' := g) (d := st.data) (B := rb) rfl
  rw [g35] at r2
  have g36' := g36 (by omega)
  have hti : (L.getD i default).1 < 2 ^ 64 := by
    rw [ins_get hI (by rw [srcR_length]; omega), srcR_get]; exact kw_lt (K := ueKey) hv (by omega)
  have hHp : ((holeAt L (p - 1) i (L.getD (p - 1) default)).take (i + 1)).getD (p - 2) default =
      L.getD (p - 2) default := holeAt_take_get (by omega) (by omega) (by omega)
  have hHl := holeAt_take_length (y := L.getD (p - 1) default) (show p - 1 ≤ i by omega) (show i < L.length by omega)
  have k2 : E.load 2 0 8 = BitVec.ofNat 64 (L.getD (p - 2) default).1 := by
    rw [load_key (K := ueKey) r2 hsc (i := p - 2) (by omega) (by rw [Nat.add_zero, ofNat0, el_add]), kb_eq, hHp]
  have htp : (L.getD (p - 2) default).1 < 2 ^ 64 := by
    rw [← hHp]; exact kw_lt (K := ueKey) hsc (by omega)
  have hr4 : E.vars 4 = BitVec.ofNat 64 xs.length := e4
  have hr32 : E.vars 32 = BitVec.ofNat 64 i := g32
  have hr36 : E.vars 36 = BitVec.ofNat 64 (32 * p) := g36'
  have hr37 : E.vars 37 = BitVec.ofNat 64 (L.getD i default).1 := g37
  have v42 : (Sym.var 42).eval E = el (sp m0) (hl xs) := g42
  have ck := c_below hr37 k2 hti htp
  have hg32 : (g 32).toNat = i := by rw [g32, toNat_small (by omega)]
  have hrestL := hole_rest (g := g) hpre hSt r1 r2 (m := 64) (by omega)
  have hw := wwRb
  simp only [Bool.and_eq_true] at hw
  obtain ⟨⟨w0, w1⟩, w2⟩ := hw
  have fill : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limI 2 32) = true →
      cpE Sy 2 32 tmpG = true → (L.getD (p - 2) default).1 ≤ (L.getD i default).1 →
      RightDone rt σ xs m0 i (holeAt L (p - 1) i (L.getD i default)) SL st'.data := by
    intro Sy st' hm hw hcp hle
    obtain ⟨hb, hv', hI', hsc', hSL'⟩ := fillE hpre hSt hA rfl hm (o := hl xs) (t := p - 2) (lo := 32) r1 r2
      (by omega) (by omega) (by omega) hw hcp hdf hinv hv gtmp hI (by rw [srcR_length]; omega) hp1 hpi (by omega)
      hsc hlt (fun _ => hle) (by omega) (.inl (by omega)) hSL0
    rw [el0] at hSL'
    exact ⟨hb, hv', hI', hsc', by omega, hSLp, hSLs, hSL'⟩
  have move : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy (limI 2 32) = true →
      cpE Sy 2 32 (ldW 2) = true → (L.getD i default).1 < (L.getD (p - 2) default).1 →
      RightHole rt σ xs m0 i (p - 1) L SL st'.data := by
    intro Sy st' hm hw hcp hbl
    obtain ⟨hb, hv', hsc', hlt', hSL'⟩ := moveE hpre hSt hA rfl hm (o := hl xs) r1 r2 hw hcp hdf hinv hv (by omega)
      (by omega) hp2 hpi hsc hlt hbl (by omega) (.inl (by omega)) hSL0
    rw [el0] at hSL'
    exact ⟨hb, hv', hI, hi1, by omega, by omega, by omega, hsc', hlt', hSLp, hSLs, hSL'⟩
  obtain ⟨⟨b32, b33, b41, b42, b36, b37, b35⟩, ⟨z32, z33, z41, z42, z37, z35⟩⟩ := gRh (E := E) rRb0
  have hsub : (subL (.var 36) 32).eval E = BitVec.ofNat 64 (32 * (p - 1)) := by
    rw [ev_subL, ev_var, hr36, ofNat_pred (by omega)]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRb
    ⟨trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- below, the hole at `1`: to `0`
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [c_p2 hr36 (by omega) (by omega), decide_eq_true_eq] at c1
    rw [ck, decide_eq_true_eq] at c2
    have hH := move hm w0 cRb0 c2
    subst c1
    have ftmp : TmpIs (gOf (σRz wRb.S0) E) (L.getD i default) := TmpIs.congr (fun w hw => by
      rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl
      · exact z37
      all_goals rfl) gtmp
    have f35 : gOf (σRz wRb.S0) E 35 = el (sp m0) (hl xs + (2 - 1 - 2)) := z35.trans v42
    have hA' := right_to_hole (B := rz) (P' := PRz rt σ xs m0) hpre hSt hA rfl rfl hm hpc okRbRz rfl rfl rfl rfl
      hrestL hH rfl g18 (z32.trans g32) (z33.trans g33) (z41.trans g41) (z42.trans g42) (z37.trans hr37) ftmp f35
      (fun h => absurd rfl h) (by decide) (by omega)
      (al_rz (h := hl xs) (regs0 rfl ((show gOf (σRz wRb.S0) E 17 = g 17 from rfl).trans (base17 hA)))
        (z42.trans g42) ((Env.base_eq (hole_regs (B := rz) rfl).1).trans g18)
        ((Env.base_eq (hole_regs (B := rz) rfl).2).trans f35)) fun _ h => h
    exact .done _ (Next.to 9 hA' (μ_inner (n := 8) (n' := 9) rfl
      (by
        show (64 - min 64 (gOf (σRz wRb.S0) E 32).toNat) * 2048 <
          (64 - min 64 (g 32).toNat) * 2048 + min 1999 (g 36).toNat
        have e1 : (gOf (σRz wRb.S0) E 32).toNat = (g 32).toNat :=
          congrArg BitVec.toNat (show gOf (σRz wRb.S0) E 32 = g 32 from z32)
        have e2 : (g 36).toNat = 32 * 2 := by rw [g36', toNat_small (by omega)]
        omega) _ _))
  · -- below: the hole one place left
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [c_p2 hr36 (by omega) (by omega), decide_eq_false_iff_not] at c1
    rw [ck, decide_eq_true_eq] at c2
    have hH := move hm w0 cRb0 c2
    have ftmp : TmpIs (gOf (σRb wRb.S0) E) (L.getD i default) := TmpIs.congr (fun w hw => by
      rcases (by omega : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3) with rfl | rfl | rfl | rfl
      · exact b37
      all_goals rfl) gtmp
    have f36 : gOf (σRb wRb.S0) E 36 = BitVec.ofNat 64 (32 * (p - 1)) := b36.trans hsub
    have f35 : gOf (σRb wRb.S0) E 35 = el (sp m0) (hl xs + (p - 1 - 2)) := by
      refine b35.trans ?_
      rw [ev_subL, ev_addS, v42, hsub, el_add, el_pred2 _ (by omega)]
      congr 1; omega
    have hA' := right_to_hole (B := rb) (P' := PRb rt σ xs m0) (p := p - 1) hpre hSt hA rfl rfl hm hpc okRbRb rfl rfl
      rfl rfl hrestL hH rfl g18 (b32.trans g32) (b33.trans g33) (b41.trans g41) (b42.trans g42) (b37.trans hr37) ftmp
      f35 (fun _ => f36) (by decide) (by omega)
      (al_rb (by omega) (regs0 rfl ((show gOf (σRb wRb.S0) E 17 = g 17 from rfl).trans (base17 hA)))
        (b42.trans g42) f36 ((Env.base_eq (hole_regs (B := rb) rfl).1).trans g18)
        ((Env.base_eq (hole_regs (B := rb) rfl).2).trans f35))
      fun _ ⟨a, b, c, d⟩ => ⟨a, b, ⟨p - 1, by omega, c⟩, d⟩
    exact .done _ (Next.to 8 hA' (μ_inner (n := 8) (n' := 8) rfl
      (by
        show (64 - min 64 (gOf (σRb wRb.S0) E 32).toNat) * 2048 + min 1999 (gOf (σRb wRb.S0) E 36).toNat <
          (64 - min 64 (g 32).toNat) * 2048 + min 1999 (g 36).toNat
        have e1 : (gOf (σRb wRb.S0) E 32).toNat = (g 32).toNat :=
          congrArg BitVec.toNat (show gOf (σRb wRb.S0) E 32 = g 32 from b32)
        have e2 : (gOf (σRb wRb.S0) E 36).toNat = 32 * (p - 1) := by rw [f36, toNat_small (by omega)]
        have e3 : (g 36).toNat = 32 * p := by rw [g36', toNat_small (by omega)]
        omega) _ _))
  · -- not below, the last element: the merge
    have c2 := hc.1
    dsimp only at c2
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_endR hr32 hr4 (by omega) (by omega), decide_eq_true_eq] at c2
    rw [ck, decide_eq_false_iff_not] at c3
    have hD := fill hm w1 cRb1 (by omega)
    exact .done _ (outR_mg hpre hSt hA rfl rfl hm hpc okRbMg rRb1 hrestL g18 g42 hD hi1 (by omega) (by decide))
  · -- not below: the next element
    have c2 := hc.1
    dsimp only at c2
    have c3 := hc.2.1
    dsimp only at c3
    rw [c_endR hr32 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c2
    rw [ck, decide_eq_false_iff_not] at c3
    have hD := fill hm w2 cRb2 (by omega)
    exact .done _ (outR_ra hpre hSt hA rfl rfl hm hpc okRbRa rRb2 hrestL g18 g32 g33 g41 g42 hD (by omega) rfl
      (by
        show _ ≤ (64 - min 64 (g 32).toNat) * 2048 + min 1999 (g 36).toNat
        rw [hg32]; omega))

/-- **From the right half's hole at `0`**: `tmp` into it, and the next element or the merge. -/
theorem rz_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 rz (PRz rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 9 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, hv, ⟨i, L, hi1, hil, hI, hp1, hpi, hsc, g32, g33, g37, gtmp, g35, -, hlt⟩,
    ⟨SL, hSLp, hSLs, hSL, g41, g42⟩⟩ := hA.p
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  rw [srcR_length] at hil
  obtain ⟨e4, -⟩ := fixed45 hpre hA
  have hSLl : SL.length = hl xs := by rw [hSLp.length_eq, srcL_length hpre]
  have hSL0 : EAt st.data (el (sp m0) 0) SL := by rw [el0]; exact hSL
  have g18 : g 18 = lc m0 := loc_ghost hA rfl (r := 1) rfl (by decide +kernel)
  have r1 := loc1 (k := k) (A := rz) (g := g) (d := st.data) rfl g18
  obtain ⟨-, r2⟩ := hole_regs (k := k) (g' := g) (d := st.data) (B := rz) rfl
  rw [g35] at r2
  have hr4 : (rz.envAt k g st.data).vars 4 = BitVec.ofNat 64 xs.length := e4
  have hr32 : (rz.envAt k g st.data).vars 32 = BitVec.ofNat 64 i := g32
  have hg32 : (g 32).toNat = i := by rw [g32, toNat_small (by omega)]
  have hrestL := hole_rest (g := g) hpre hSt r1 r2 (m := 32) (by omega)
  have hw := wwRz
  simp only [Bool.and_eq_true] at hw
  obtain ⟨w0, w1⟩ := hw
  have fill : ∀ {Sy : SState} {st' : MachineState}, Match (rz.envAt k g st.data) Sy st'.data →
      writesWithin Sy (limI 2 0) = true → cpE Sy 2 0 tmpG = true →
      RightDone rt σ xs m0 i (holeAt L (1 - 1) i (L.getD i default)) SL st'.data := by
    intro Sy st' hm hw hcp
    obtain ⟨hb, hv', hI', hsc', hSL'⟩ := fillE hpre hSt hA rfl hm (o := hl xs) (t := 1 - 2) (lo := 0) (p := 1) r1 r2
      (by omega) (by omega) (by omega) hw hcp hdf hinv hv gtmp hI (by rw [srcR_length]; omega) hp1 hpi (by omega) hsc
      hlt (fun h => absurd h (by decide)) (by omega) (.inl (by omega)) hSL0
    rw [el0] at hSL'
    exact ⟨hb, hv', hI', hsc', by omega, hSLp, hSLs, hSL'⟩
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wRz ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · have c2 := hc.1
    dsimp only at c2
    rw [c_endR hr32 hr4 (by omega) (by omega), decide_eq_true_eq] at c2
    have hD := fill hm w0 cRz0
    exact .done _ (outR_mg hpre hSt hA rfl rfl hm hpc okRzMg rRz0 hrestL g18 g42 hD hi1 (by omega) (by decide))
  · have c2 := hc.1
    dsimp only at c2
    rw [c_endR hr32 hr4 (by omega) (by omega), decide_eq_false_iff_not] at c2
    have hD := fill hm w1 cRz1
    exact .done _ (outR_ra hpre hSt hA rfl rfl hm hpc okRzRa rRz1 hrestL g18 g32 g33 g41 g42 hD (by omega) rfl
      (by
        show _ ≤ (64 - min 64 (g 32).toNat) * 2048
        rw [hg32]; omega))

end

end

end ProverAsm.Bus.X64.Sort.SmallE
