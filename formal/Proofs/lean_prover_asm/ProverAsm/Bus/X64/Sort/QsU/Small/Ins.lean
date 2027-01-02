module

public import ProverAsm.Bus.X64.Sort.QsU.Small.Pres

/-!
# `small_sort_network`'s insertion

`insertion_sort_shift_left` from the presorted count `c`, in place in the region (`SmallP.Lists.Ins`): `n9_step` its
first step or none; `ia_step` step `i`'s head: `tmp = M[i]` stays when not below `M[i - 1]`, else the hole opens at
`i`; `ib_step` the element before the hole moves into it; `ic_step` the next comparison; `ie_step` `tmp` into the
hole (`SmallP.ins_step`). `n20_step`: after a region, the return below `18` elements, the second region's presort,
or the merge.
-/

namespace ProverAsm.Bus.X64.Sort.QsU.Small

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.Qs
open ProverAsm.Bus.X64.Sort.QsU (F Le jt labels0 len_bound cut_rs0 cut_dirty')
open ProverAsm.Bus.X64.Sort.QsL (σOf limOf)
open ProverAsm.Bus.X64.Sort.SmallP (Ins ins_step ins_done ev_mul ev_ultN)
open ProverX64V3Clmul.Std.UsizeLt4

set_option Elab.async false

@[expose] public section

/-! ## Values -/

theorem add_m (a b : Nat) (hb : b ≤ a) (hb' : b ≤ 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 (2 ^ 64 - b) = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.add_mod_mod, Nat.mod_add_mod, show a + (2 ^ 64 - b) = (a - b) + 2 ^ 64 by omega, Nat.add_mod_right]

theorem off_eq {x : BitVec 64} {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    x + BitVec.ofNat 64 a = x + BitVec.ofNat 64 b ↔ a = b := by
  refine ⟨fun h => (ofNat_inj ha hb).mp ?_, fun h => by rw [h]⟩
  have := congrArg (fun y => y - x) h
  simpa only [BitVec.add_comm x, BitVec.add_sub_cancel] using this

/-- `8 p - 16`. -/
theorem add_m16 {p : Nat} (hp : 2 ≤ p) :
    BitVec.ofNat 64 (8 * p) + BitVec.ofNat 64 m16 = BitVec.ofNat 64 (8 * (p - 2)) := by
  rw [show 8 * (p - 2) = 8 * p - 16 by omega]; exact add_m _ _ (by omega) (by decide)

/-- `8 (p - 2) + 16`. -/
theorem add_16 {p : Nat} (hp : 2 ≤ p) :
    BitVec.ofNat 64 (8 * (p - 2)) + BitVec.ofInt 64 16 = BitVec.ofNat 64 (8 * p) := by
  rw [show BitVec.ofInt 64 16 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, show 8 * (p - 2) + 16 = 8 * p by omega]

/-- `-8 + 8 p`. -/
theorem m8_add {p : Nat} (hp : 1 ≤ p) :
    BitVec.ofNat 64 m8 + BitVec.ofNat 64 (8 * p) = BitVec.ofNat 64 (8 * (p - 1)) := by
  rw [BitVec.add_comm, show 8 * (p - 1) = 8 * p - 8 by omega]; exact add_m _ _ (by omega) (by decide)

theorem default_nat : (default : Nat) = 0 := rfl

section
variable [Kraken.Labels]

/-- A ghost an edge keeps. -/
theorem gk [Host] {σ' js : List (Nat × Sym)} (h : gEq σ' js = true) {A : Cut2} {k : Nat} {g : Nat → BitVec 64}
    {d : MachineData} (j : Nat) (hj : (j, Sym.var j) ∈ js := by decide) : gOf σ' (A.envAt k g d) j = g j :=
  gEq_ev h _ j (.var j) hj

variable {rt : Runtime} {S : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {g : Nat → BitVec 64} {d : MachineData} {w : Bool} {pre cur A R : List Nat}

theorem Rg.lt64 (h : Rg rt S σ xs m0 g d w pre cur A R) {i : Nat} (hi : i < R.length) : R.getD i 0 < 2 ^ 64 :=
  (h.elem hi).1

/-- A load of the region's element `r` through region 2 at `g j` (`r = o + q`, `o` words in). -/
theorem Rg.load (h : Rg rt S σ xs m0 g d w pre cur A R) {E : Env} {j m r : Nat}
    (hr2 : E.regions[2]? = some (g j, m)) (hmem : E.mem0 = d.dmem) {o : Nat} (hj : g j = g 24 + BitVec.ofNat 64 (8 * o))
    {q : Nat} (hq : r = o + q) (hr : r < R.length) :
    E.load 2 (8 * q) 8 = BitVec.ofNat 64 (R.getD r 0) := by
  subst hq
  have hu := h.elem hr
  rw [← hmem, Nat.mul_add, ← addr_add, ← hj] at hu
  exact Coarsen.load_usize hr2 hu

/-- The region's element `r`'s address. -/
theorem Rg.addrR (h : Rg rt S σ xs m0 g d w pre cur A R) (hlb : 8 * xs.length < 2 ^ 63) {a b : Nat}
    (hab : (g 24 + BitVec.ofNat 64 (8 * a) = g 24 + BitVec.ofNat 64 (8 * b))) (ha : a ≤ R.length)
    (hb : b ≤ R.length) : a = b := by
  have := h.mlen
  simp only [List.length_append, List.length_drop] at this
  have := (off_eq (x := g 24) (a := 8 * a) (b := 8 * b) (by omega) (by omega)).mp hab
  omega

end

/-- `l` with `x` at `p`. -/
theorem set_split {l : List Nat} {p : Nat} (hp : p < l.length) (x : Nat) :
    l.take p ++ [x] ++ l.drop (p + 1) = l.set p x := by
  rw [List.set_eq_take_append_cons_drop]; simp [hp]

/-! ## Lists -/

theorem hget_lt {M : List Nat} {h i r : Nat} {y : Nat} (hr : r < h) (hh : h ≤ i) (hi : i < M.length) :
    (holeAt M h i y).getD r 0 = M.getD r 0 := holeAt_get_lt hr hh hi

theorem hlen {M : List Nat} {h i : Nat} {y : Nat} (hh : h ≤ i) (hi : i < M.length) :
    (holeAt M h i y).length = M.length := holeAt_length hh hi

/-- `x` stored at the hole. -/
theorem hole_put {M : List Nat} {h i : Nat} {y : Nat} (hh : h ≤ i) (hi : i < M.length) (x : Nat) :
    (holeAt M h i y).take h ++ [x] ++ (holeAt M h i y).drop (h + 1) = holeAt M h i x := by
  rw [set_split (by rw [hlen hh hi]; omega), holeAt_set hh hi]

/-! ## The code's tests -/

section
variable [Kraken.Labels] {E : Env}

/-- `&s[i + 1]` the region's end. -/
theorem c_last {i len : Nat} {b : BitVec 64} (h44 : E.vars 44 = b + BitVec.ofNat 64 (8 * i))
    (h43 : E.vars 43 = b + BitVec.ofNat 64 (8 * len)) (hi : 8 * (i + 1) < 2 ^ 64) (hl : 8 * len < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.var 44)) (.var 43)).eval E = decide (i + 1 = len) := by
  rw [ev_eq, ev_add]
  show decide (BitVec.ofNat 64 8 + E.vars 44 = E.vars 43) = _
  rw [h44, h43, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * i + 8 = 8 * (i + 1) by ring]
  exact decide_eq_decide.mpr ((off_eq hi hl).trans (by omega))

end

/-! ## Each step's ghosts -/

section
variable {g g' : Nat → BitVec 64}

/-- Into step `i + 1`'s head: the end kept, `&s[i + 1]`, `8 (i + 1)`, `&s[i]`. -/
theorem step_next {len : Nat} {s M M' : List Nat} {i : Nat} (hS : Step len s M i g) (hI : Ins id s M' (i + 1))
    (hil : i + 1 < len) (h64 : M'.getD (i + 1) 0 < 2 ^ 64) (h24 : g' 24 = g 24) (h43 : g' 43 = g 43)
    (h44 : g' 44 = BitVec.ofNat 64 8 + g 44) (h45 : g' 45 = BitVec.ofNat 64 8 + g 45)
    (h46 : g' 46 = BitVec.ofNat 64 8 + g 44 + BitVec.ofNat 64 m8) :
    Step len s M' (i + 1) g' ∧ g' 46 = g' 24 + BitVec.ofNat 64 (8 * (i + 1 - 1)) ∧
      g' 44 = g' 46 + BitVec.ofInt 64 8 := by
  obtain ⟨-, hi1, -, -, g43, g44, g45⟩ := hS
  have e44 : g' 44 = g' 24 + BitVec.ofNat 64 (8 * (i + 1)) := by
    rw [h44, g44, h24, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * i + 8 = 8 * (i + 1) by ring]
  have e46 : g' 46 = g' 24 + BitVec.ofNat 64 (8 * (i + 1 - 1)) := by
    rw [h46, ← h44, e44, BitVec.add_assoc, show m8 = 2 ^ 64 - 8 from rfl, add_m _ _ (by omega) (by decide),
      show 8 * (i + 1) - 8 = 8 * (i + 1 - 1) by omega]
  refine ⟨⟨hI, by omega, hil, h64, by rw [h43, g43, h24], e44, by rw [h45, g45, ← BitVec.ofNat_add, show 8 + 8 * i = 8
      * (i + 1) by ring]⟩,
    e46, ?_⟩
  rw [e44, e46, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 8 * (i + 1 - 1) + 8 = 8 * (i + 1) by omega]

theorem toNat8 {x : Nat} (h : 8 * x < 2 ^ 64) : (BitVec.ofNat 64 (8 * x)).toNat / 8 = x := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]; omega

end

/-! ## The insertion's steps -/

section
variable [Host] {rt : Runtime} {S L k : Nat} {σ : RtState} {xs : List Nat} {m0 : MachineData}
  {g : Nat → BitVec 64} {st : MachineState} {w : Bool}

theorem ev_v {A : Cut2} {d : MachineData} (j : Nat) : (Sym.var j).eval (A.envAt k g d) = g j := rfl

/-- **After the presort**: the insertion's first step, or the region done. -/
theorem n9_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F k S σ xs m0 n9 (factK rt S σ xs m0 w 9) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 (μ (jOf w 9) g st.data)) st := by
  obtain ⟨pre, cur, A', M, c, hR, g25, g39, hc1, hcl, hI⟩ := hA.p
  have hsl : (src cur w).length = rln cur.length w := src_length hR.w18
  have hML : M.length = rln cur.length w := hR.rlen
  have hrl : rln cur.length w ≤ 32 := by have := rlo_rln (n := cur.length) hR.w18; have := hR.n32; omega
  have hlb := len_bound hpre
  have hl := lim0 (A := n9) (g := g) (xs := xs) (m0 := m0) rfl
  set E := n9.envAt k g st.data with hE
  have v39 : (Sym.var 39).eval E = BitVec.ofNat 64 c := g39
  have v25 : (Sym.var 25).eval E = BitVec.ofNat 64 (rln cur.length w) := g25
  have cEq := ev_eqN v39 v25 (by omega) (by omega)
  have cLt := ev_ultN v39 v25 (by omega) (by omega)
  refine At2.walk hp hA (cuts := cutsN) (jt := jt) wN9 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the count past the region: none
    have c1 := hc.1
    dsimp only at c1
    change ((!(SBool.cmp .ult .W64 (.var 39) (.var 25)).eval E) && !(SBool.cmp .eq .W64 (.var 39) (.var 25)).eval E) =
      true at c1
    rw [cLt, cEq] at c1
    simp at c1
    omega
  · -- the first step
    have c1 := hc.1
    dsimp only at c1
    rw [ev_not, cEq] at c1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at c1
    have hcl' : c < rln cur.length w := by omega
    have keep := keepS gN9Ia (A := n9) (k := k) (g := g) (d := st.data)
      (by simp [kS])
    have hR' := hR.leaf0 hpre hS hA rfl (dS rfl) hm (ww_of_edgeOk2 okN9Ia) keep
    set g' := gOf (σOf ia wN9.S1) E with hg'
    have e24 : g' 24 = g 24 := keep 24 (by simp)
    have ec8 : c8.eval E = BitVec.ofNat 64 (8 * c) := ev_shl3W32 v39 (by omega)
    have g43 : g' 43 = g' 24 + BitVec.ofNat 64 (8 * rln cur.length w) := by
      rw [hg', gEq_ev gN9Ia E 43 (.bin .add .W64 (.var 24) (.bin .mul .W64 (.var 25) (.lit 8))) (by simp), ev_add,
        ev_mul, v25, ← hg', e24]
      exact congrArg _ (mul8 _)
    have g44 : g' 44 = g' 24 + BitVec.ofNat 64 (8 * c) := by
      rw [hg', gEq_ev gN9Ia E 44 (.bin .add .W64 (.var 24) c8) (by simp), ev_add, ec8, ← hg', e24]; rfl
    have g45 : g' 45 = BitVec.ofNat 64 (8 * c) := by rw [hg', gEq_ev gN9Ia E 45 c8 (by simp), ec8]
    have g46 : g' 46 = g' 24 + BitVec.ofNat 64 (8 * (c - 1)) := by
      rw [hg', gEq_ev gN9Ia E 46 (.bin .add .W64 (.bin .add .W64 (.var 24) c8) (.lit m8)) (by simp), ev_add, ev_add,
        ec8, show (Sym.var 24).eval E = g 24 from rfl, ← hg', e24,
        show (Sym.lit m8).eval E = BitVec.ofNat 64 (2 ^ 64 - 8) from rfl, BitVec.add_assoc,
        add_m _ _ (by omega) (by decide), show 8 * c - 8 = 8 * (c - 1) by omega]
    have hin := hR'.inSl (o := c - 1) (m := 2) (by rw [hR'.rlen]; omega)
    rw [← g46] at hin
    refine .done _ (Next.to w 10 (by decide) (to_s1 (B := ia) hpre hS hA rfl rfl rfl (dS rfl) hm hpc okN9Ia hl rfl rfl
      rfl rfl rfl rfl (by decide) hin ?_ ⟨pre, cur, A', M, c, hR',
        ⟨hI, hc1, hcl', hR'.lt64 (by omega), g43, g44, g45⟩, g46⟩) (μ_rk (by decide) (by decide) _ _ _))
    show g' 44 = g' 46 + BitVec.ofInt 64 8
    rw [g44, g46, show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, addr_add]
    congr 2; omega
  · -- the region done
    have c1 := hc.1
    dsimp only at c1
    rw [ev_not, cEq] at c1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at c1
    have keep := keepS gN9N20 (A := n9) (k := k) (g := g) (d := st.data)
    have hR' := hR.leaf0 hpre hS hA rfl (dS rfl) hm (ww_of_edgeOk2 okN9N20) keep
    rw [c1, ← hsl] at hI
    obtain ⟨hp', hs'⟩ := ins_done hI
    exact .done _ (Next.to w 14 (by decide) (to_sn (B := n20) hpre hS hA rfl rfl rfl (dS rfl) hm hpc okN9N20 hl rfl rfl
      rfl rfl rfl rfl ⟨pre, cur, A', M, hR', hp', hs'⟩) (μ_rk (by decide) (by decide) _ _ _))


/-- The insertion's bounds at a step. -/
theorem step_bounds (hpre : QsU.Pre rt S L σ xs m0) {d : MachineData} {pre cur A' R : List Nat}
    (hR : Rg rt S σ xs m0 g d w pre cur A' R) : rln cur.length w ≤ 32 ∧ R.length = rln cur.length w ∧
      8 * xs.length < 2 ^ 63 ∧ (src cur w).length = rln cur.length w := by
  have := rlo_rln (n := cur.length) hR.w18; have := hR.n32
  exact ⟨by omega, hR.rlen, len_bound hpre, src_length hR.w18⟩

/-- **Step `i`'s head**: `tmp = s[i]` not below `s[i - 1]`, the next step or the region done; else the hole at `i`. -/
theorem ia_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F k S σ xs m0 ia (factK rt S σ xs m0 w 10) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 (μ (jOf w 10) g st.data)) st := by
  obtain ⟨pre, cur, A', M, i, hR, hSt, g46⟩ := hA.p
  obtain ⟨hI, hi1, hil, hlt64, g43, g44, g45⟩ := id hSt
  obtain ⟨hrl, hML, hlb, hsl⟩ := step_bounds hpre hR
  have r2 : (ia.envAt k g st.data).regions[2]? = some (g 46, 16) := reg2 rfl
  have hin : InSl 8 xs m0 (g 46) 16 := by
    have := hR.inSl (o := i - 1) (m := 2) (by omega); rw [← g46] at this; exact this
  have hl : LimOk 8 F xs m0 ia g (limOf ia) := lim2 rfl (reg2 rfl) hin
  have l0 : (ia.envAt k g st.data).load 2 0 8 = BitVec.ofNat 64 (M.getD (i - 1) 0) :=
    hR.load (q := 0) r2 rfl g46 (by omega) (by omega)
  have l1 : (ia.envAt k g st.data).load 2 8 8 = BitVec.ofNat 64 (M.getD i 0) := hR.load (q := 1) r2 rfl g46 (by
      omega) (by omega)
  have hm1 : M.getD (i - 1) 0 < 2 ^ 64 := hR.lt64 (by omega)
  have ck : (SBool.not (.cmp .ult .W64 (.load 2 8 8) (.load 2 0 8))).eval (ia.envAt k g st.data) =
      decide (M.getD (i - 1) 0 ≤ M.getD i 0) := by
    rw [ev_not, ev_ultN (by rw [ev_load, l1]) (by rw [ev_load, l0]) hlt64 hm1]
    rw [← decide_not]; exact decide_eq_decide.mpr Nat.not_lt
  have ce := c_last (E := ia.envAt k g st.data) (i := i) (len := rln cur.length w) g44 g43 (by omega) (by omega)
  have hsrc : i < (src cur w).length := by omega
  -- not below: step `i` done
  have next : M.getD (i - 1) 0 ≤ M.getD i 0 → Ins id (src cur w) M (i + 1) := fun hle => by
    have := ins_step (key := id) (h := i) hsrc hI le_rfl (fun _ => hle) (fun r h1 h2 => by omega)
    rwa [holeAt_self (by omega)] at this
  refine At2.walk hp hA (cuts := cutsN) (jt := jt) wIa ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the region done
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [ce, decide_eq_true_eq] at c1
    rw [ck, decide_eq_true_eq] at c2
    have hI' := next c2
    rw [c1, ← hsl] at hI'
    obtain ⟨hp', hs'⟩ := ins_done hI'
    have hR' := hR.leaf0 hpre hS hA rfl (dS rfl) hm wwIa0 (keepS gIaN20 (A := ia) (k := k) (g := g) (d := st.data))
    exact .done _ (Next.to w 14 (by decide) (to_sn (B := n20) (Sy := wIa.S0) hpre hS hA rfl rfl rfl (dS rfl) hm hpc
        okIaN20 hl rfl rfl
      rfl rfl rfl rfl ⟨pre, cur, A', M, hR', hp', hs'⟩) (μ_rk (by decide) (by decide) _ _ _))
  · -- the next step
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [ce, decide_eq_false_iff_not] at c1
    rw [ck, decide_eq_true_eq] at c2
    have hR' := hR.leaf0 hpre hS hA rfl (dS rfl) hm wwIa0 (keepS gIaIa (A := ia) (k := k) (g := g) (d := st.data))
    have k24 : (gOf (σOf ia wIa.S0) (ia.envAt k g st.data)) 24 = g 24 := gEq_ev gIaIa (ia.envAt k g st.data) 24 (.var
        24)
    obtain ⟨hSt', e46, e44⟩ := step_next hSt (next c2) (by omega) (hR'.lt64 (by omega)) k24
      (gEq_ev gIaIa (ia.envAt k g st.data) 43 (.var 43))
      (by rw [gEq_ev gIaIa (ia.envAt k g st.data) 44 (.bin .add .W64 (.lit 8) (.var 44)), ev_add]; rfl)
      (by rw [gEq_ev gIaIa (ia.envAt k g st.data) 45 (.bin .add .W64 (.lit 8) (.var 45)), ev_add]; rfl)
      (by
        rw [gEq_ev gIaIa (ia.envAt k g st.data) 46 (.bin .add .W64 (.bin .add .W64 (.lit 8) (.var 44)) (.lit m8)),
          ev_add, ev_add]
        rfl)
    have hin' := hR'.inSl (o := i + 1 - 1) (m := 2) (by omega)
    rw [← e46] at hin'
    refine .done _ (Next.to w 10 (by decide) (to_s1 (B := ia) (Sy := wIa.S0) hpre hS hA rfl rfl rfl (dS rfl) hm hpc
        okIaIa hl rfl rfl
      rfl rfl rfl rfl (by decide) hin' e44 ⟨pre, cur, A', M, i + 1, hR', hSt', e46⟩) (μ_in (by decide) rfl ?_ _))
    simp only [inner, hSt'.2.2.2.2.2.2, g45, toNat8 (show 8 * (i + 1) < 2 ^ 64 by omega),
      toNat8 (show 8 * i < 2 ^ 64 by omega)]
    omega
  · -- below: the hole at `i`
    have c2 := hc.1
    dsimp only at c2
    rw [ck, decide_eq_false_iff_not] at c2
    have hR' := hR.leaf0 hpre hS hA rfl (dS rfl) hm wwIa1 (keepS gIaIb (A := ia) (k := k) (g := g) (d := st.data))
    rw [← holeAt_self (L := M) (i := i) (by omega)] at hR'
    have k24 : (gOf (σOf ib wIa.S1) (ia.envAt k g st.data)) 24 = g 24 := gEq_ev gIaIb (ia.envAt k g st.data) 24 (.var
        24)
    have k45 : (gOf (σOf ib wIa.S1) (ia.envAt k g st.data)) 45 = g 45 := gEq_ev gIaIb (ia.envAt k g st.data) 45 (.var
        45)
    have hSt' : Step (rln cur.length w) (src cur w) M i (gOf (σOf ib wIa.S1) (ia.envAt k g st.data)) :=
      ⟨hI, hi1, hil, hlt64, by rw [show (gOf (σOf ib wIa.S1) (ia.envAt k g st.data)) 43 = g 43 from gEq_ev gIaIb
          (ia.envAt k g st.data) 43 (.var 43), k24]; exact g43,
        by rw [show (gOf (σOf ib wIa.S1) (ia.envAt k g st.data)) 44 = g 44 from gEq_ev gIaIb (ia.envAt k g st.data) 44
            (.var 44), k24]; exact g44, k45.trans g45⟩
    have e47 : (gOf (σOf ib wIa.S1) (ia.envAt k g st.data)) 47 = BitVec.ofNat 64 (8 * i) := (gEq_ev gIaIb (ia.envAt k g
        st.data) 47 (.var 45)).trans g45
    have e50 : (gOf (σOf ib wIa.S1) (ia.envAt k g st.data)) 50 = (gOf (σOf ib wIa.S1) (ia.envAt k g
        st.data)) 24 + BitVec.ofNat 64 (8 * i) := by
      rw [show (gOf (σOf ib wIa.S1) (ia.envAt k g st.data)) 50 = g 24 + g 45 from gEq_ev gIaIb (ia.envAt k g st.data)
          50 (.bin .add .W64 (.var 24) (.var 45)), k24, g45]
    have hin' := hR'.inSl (o := i) (m := 1) (by rw [hR'.rlen]; omega)
    rw [← e50] at hin'
    have hP : PIb rt S σ xs m0 w (gOf (σOf ib wIa.S1) (ia.envAt k g st.data)) st'.data :=
      ⟨pre, cur, A', M, i, i, M.getD i default, hR', hSt', hi1, le_rfl, e47,
        (gEq_ev gIaIb (ia.envAt k g st.data) 48 (.load 2 8 8)).trans l1,
        (gEq_ev gIaIb (ia.envAt k g st.data) 49 (.load 2 0 8)).trans l0, by rw [e50], Nat.lt_of_not_le c2,
        fun r h1 h2 => by omega⟩
    have hal : (Sym.bin .add .W64 (.var 24) (.var 47)).eval
        (ib.envAt k (gOf (σOf ib wIa.S1) (ia.envAt k g st.data)) st'.data) =
        gOf (σOf ib wIa.S1) (ia.envAt k g st.data) 50 + BitVec.ofInt 64 0 := by
      show (gOf (σOf ib wIa.S1) (ia.envAt k g st.data)) 24 + (gOf (σOf ib wIa.S1) (ia.envAt k g st.data)) 47 = _
      rw [e50, e47, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hAt := to_s1 (B := ib) (Sy := wIa.S1) hpre hS hA rfl rfl rfl (dS rfl) hm hpc okIaIb hl rfl rfl rfl rfl rfl rfl
      (by decide) hin' hal hP
    refine .done _ (Next.to w 11 (by decide) hAt ?_)
    rw [μ_jOf w (by decide)]
    simp only [rk, inner, e47, k45, g45, toNat8 (show 8 * i < 2 ^ 64 by omega)]
    omega


omit [Host] in
theorem hshift {M : List Nat} {h i : Nat} (hh0 : 0 < h) (hh : h ≤ i) (hi : i < M.length) :
    holeAt M h i (M.getD (h - 1) 0) = holeAt M (h - 1) i (M.getD (h - 1) 0) := holeAt_shift hh0 hh hi

omit [Host] in
/-- A word a leaf writes, from its `wordW` check. -/
theorem word_of [Kraken.Labels] {Sy : SState} {v : Sym} (h : wordW Sy 2 0 v = true) :
    ∀ t < 8, findWrite 2 (0 + t) Sy.mem = some (v, t) := fun t ht => by
  have := List.all_eq_true.mp h t (List.mem_range.2 ht)
  exact beq_iff_eq.mp this

/-- **The element before the hole into it**: `p = 1`, `tmp` into the hole at `0`; else the next comparison. -/
theorem ib_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F k S σ xs m0 ib (factK rt S σ xs m0 w 11) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 (μ (jOf w 11) g st.data)) st := by
  obtain ⟨pre, cur, A', M, i, p, y, hR, hSt, hp1, hpi, g47, g48, g49, g50, hlt, hgt⟩ := hA.p
  obtain ⟨hI, hi1, hil, hlt64, g43, g44, g45⟩ := id hSt
  obtain ⟨hrl, hRL, hlb, hsl⟩ := step_bounds hpre hR
  have hML : M.length = rln cur.length w := hI.1.trans hsl
  rw [hlen hpi (by omega)] at hRL
  have r2 : (ib.envAt k g st.data).regions[2]? = some (g 50, 8) := reg2 rfl
  have hin : InSl 8 xs m0 (g 50) 8 := by
    have := hR.inSl (o := p) (m := 1) (by rw [hlen hpi (by omega)]; omega); rw [← g50] at this; exact this
  have hl : LimOk 8 F xs m0 ib g (limOf ib) := lim2 rfl (reg2 rfl) hin
  have hx64 : M.getD (p - 1) 0 < 2 ^ 64 := by
    have := hR.lt64 (i := p - 1) (by rw [hlen hpi (by omega)]; omega)
    rwa [hget_lt (by omega) hpi (by omega)] at this
  -- the leaf's store: `M[p - 1]` into the hole, which moves to `p - 1`
  have put : ∀ {Sy : SState} {st' : MachineState}, Match (ib.envAt k g st.data) Sy st'.data → wordW Sy 2 0 (.var
      49) = true →
      writesWithin Sy [(0, 0, F), (2, 0, 8 * 1)] = true → ∀ {g' : Nat → BitVec 64},
      (∀ j ∈ [20, 21, 40, 41, 42, 24], g' j = g j) →
      Rg rt S σ xs m0 g' st'.data w pre cur A' (holeAt M (p - 1) i (M.getD (p - 1) 0)) := by
    intro Sy st' hm hW hw g' keep
    have hu := usize_write hm.mem r2 (o := 0) (by omega) (word_of hW)
    have hx : ((Sym.var 49).eval (ib.envAt k g st.data)).toNat = M.getD (p - 1) 0 := by
      show (g 49).toNat = _; rw [g49, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64]
    rw [hx] at hu
    have hy : ElemsAt UsizeAt 8 st'.data.dmem (g 24 + BitVec.ofNat 64 (8 * p)) [M.getD (p - 1) 0] := fun j hj => by
      obtain rfl : j = 0 := by simp at hj; omega
      show UsizeAt _ (off (g 24 + BitVec.ofNat 64 (8 * p)) (8 * 0)) _
      rw [← g50]; exact hu
    have hR' := hR.leafW hpre hS hA rfl (dS rfl) hm (o := p) (m := 1) hw (by rw [hlen hpi (by omega)]; omega)
      (by rw [← g50]; exact r2) (by exact hl) rfl hy keep
    rwa [hole_put hpi (by omega), hshift (by omega) hpi (by omega)] at hR'
  have v47 : (Sym.var 47).eval (ib.envAt k g st.data) = BitVec.ofNat 64 (8 * p) := g47
  have cp := ev_eqN v47 (b := .lit 8) (y := 8) rfl (by omega) (by decide)
  refine At2.walk hp hA (cuts := cutsN) (jt := jt) wIb ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `p = 1`: `tmp` into the hole at `0`
    have c1 := hc.1
    dsimp only at c1
    rw [cp, decide_eq_true_eq] at c1
    obtain rfl : p = 1 := by omega
    have hR' := put hm wrIb0 (by exact ww_of_edgeOk2 okIbIe) (keepS gIbIe (A := ib) (k := k) (g := g) (d := st.data))
    have k24 : (gOf (σOf ie wIb.S0) (ib.envAt k g st.data)) 24 = g 24 := gEq_ev gIbIe (ib.envAt k g st.data) 24 (.var
        24)
    have k45 : (gOf (σOf ie wIb.S0) (ib.envAt k g st.data)) 45 = g 45 := gEq_ev gIbIe (ib.envAt k g st.data) 45 (.var
        45)
    have hSt' : Step (rln cur.length w) (src cur w) M i (gOf (σOf ie wIb.S0) (ib.envAt k g st.data)) :=
      ⟨hI, hi1, hil, hlt64, by rw [show (gOf (σOf ie wIb.S0) (ib.envAt k g st.data)) 43 = g 43 from gEq_ev gIbIe
          (ib.envAt k g st.data) 43 (.var 43), k24]; exact g43,
        by rw [show (gOf (σOf ie wIb.S0) (ib.envAt k g st.data)) 44 = g 44 from gEq_ev gIbIe (ib.envAt k g st.data) 44
            (.var 44), k24]; exact g44, k45.trans g45⟩
    have e52 : (gOf (σOf ie wIb.S0) (ib.envAt k g st.data)) 52 = (gOf (σOf ie wIb.S0) (ib.envAt k g
        st.data)) 24 + BitVec.ofNat 64 (8 * 0) := by
      rw [show (gOf (σOf ie wIb.S0) (ib.envAt k g st.data)) 52 = g 24 from gEq_ev gIbIe (ib.envAt k g st.data) 52 (.var
          24), k24]
      exact (BitVec.add_zero _).symm
    have hin' := hR'.inSl (o := 0) (m := 1) (by rw [hR'.rlen]; omega)
    rw [← e52] at hin'
    have hP : PIe rt S σ xs m0 w (gOf (σOf ie wIb.S0) (ib.envAt k g st.data)) st'.data :=
      ⟨pre, cur, A', M, i, 0, _, hR', hSt', by omega, e52, (gEq_ev gIbIe (ib.envAt k g st.data) 48 (.var 48)).trans g48,
        fun h => absurd h (Nat.lt_irrefl 0), fun r _ h2 => by
          rcases Nat.eq_zero_or_pos r with rfl | hr
          · exact hlt
          · exact hgt r hr h2⟩
    have hAt := to_s1 (B := ie) (Sy := wIb.S0) hpre hS hA rfl rfl rfl (dS rfl) hm hpc okIbIe hl rfl rfl rfl rfl rfl rfl
      (by decide) hin' (by rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl) hP
    refine .done _ (Next.to w 13 (by decide) hAt ?_)
    rw [μ_jOf w (by decide)]
    simp only [rk, inner, k45, g45, toNat8 (show 8 * i < 2 ^ 64 by omega)]
    omega
  · -- the next comparison
    have c1 := hc.1
    dsimp only at c1
    rw [cp, decide_eq_false_iff_not] at c1
    have hR' := put hm wrIb1 (by exact ww_of_edgeOk2 okIbIc) (keepS gIbIc (A := ib) (k := k) (g := g) (d := st.data))
    have k24 : (gOf (σOf ic wIb.S1) (ib.envAt k g st.data)) 24 = g 24 := gEq_ev gIbIc (ib.envAt k g st.data) 24 (.var
        24)
    have k45 : (gOf (σOf ic wIb.S1) (ib.envAt k g st.data)) 45 = g 45 := gEq_ev gIbIc (ib.envAt k g st.data) 45 (.var
        45)
    have k47 : (gOf (σOf ic wIb.S1) (ib.envAt k g st.data)) 47 = g 47 := gEq_ev gIbIc (ib.envAt k g st.data) 47 (.var
        47)
    have hSt' : Step (rln cur.length w) (src cur w) M i (gOf (σOf ic wIb.S1) (ib.envAt k g st.data)) :=
      ⟨hI, hi1, hil, hlt64, by rw [show (gOf (σOf ic wIb.S1) (ib.envAt k g st.data)) 43 = g 43 from gEq_ev gIbIc
          (ib.envAt k g st.data) 43 (.var 43), k24]; exact g43,
        by rw [show (gOf (σOf ic wIb.S1) (ib.envAt k g st.data)) 44 = g 44 from gEq_ev gIbIc (ib.envAt k g st.data) 44
            (.var 44), k24]; exact g44, k45.trans g45⟩
    have e51 : (gOf (σOf ic wIb.S1) (ib.envAt k g st.data)) 51 =
        (gOf (σOf ic wIb.S1) (ib.envAt k g st.data)) 24 + BitVec.ofNat 64 (8 * (p - 2)) := by
      have h51 := gEq_ev gIbIc (ib.envAt k g st.data) 51 (.bin .add .W64 (.bin .add .W64 (.var 24) (.var 47)) (.lit
          m16))
      rw [h51, k24, ev_add, ev_add, BitVec.add_assoc]
      exact congrArg (g 24 + ·) ((congrArg (· + BitVec.ofNat 64 m16) g47).trans (add_m16 (by omega)))
    have hin' := hR'.inSl (o := p - 2) (m := 1) (by rw [hR'.rlen]; omega)
    rw [← e51] at hin'
    have hP : PIc rt S σ xs m0 w (gOf (σOf ic wIb.S1) (ib.envAt k g st.data)) st'.data :=
      ⟨pre, cur, A', M, i, p, _, hR', hSt', by omega, hpi, k47.trans g47, (gEq_ev gIbIc (ib.envAt k g st.data) 48 (.var
          48)).trans g48,
        e51, fun r h1 h2 => by
          rcases Nat.eq_or_lt_of_le h1 with rfl | hr
          · exact hlt
          · exact hgt r (by omega) h2⟩
    have hal : (Sym.bin .add .W64 (.var 24) (.var 47)).eval (ic.envAt k (gOf (σOf ic wIb.S1) (ib.envAt k g st.data))
        st'.data) =
        (gOf (σOf ic wIb.S1) (ib.envAt k g st.data)) 51 + BitVec.ofInt 64 16 := by
      show (gOf (σOf ic wIb.S1) (ib.envAt k g st.data)) 24 + (gOf (σOf ic wIb.S1) (ib.envAt k g st.data)) 47 = _
      rw [e51, k47, g47, BitVec.add_assoc, add_16 (by omega)]
    have hAt := to_s1 (B := ic) (Sy := wIb.S1) hpre hS hA rfl rfl rfl (dS rfl) hm hpc okIbIc hl rfl rfl rfl rfl rfl rfl
      (by decide) hin' hal hP
    refine .done _ (Next.to w 12 (by decide) hAt ?_)
    rw [μ_jOf w (by decide)]
    simp only [rk, inner, k45, g45, k47, g47, toNat8 (show 8 * i < 2 ^ 64 by omega),
      toNat8 (show 8 * p < 2 ^ 64 by omega)]
    omega


/-- **The next comparison**: `tmp` below `s[p - 2]`, the hole moves on; else `tmp` into the hole at `p - 1`. -/
theorem ic_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F k S σ xs m0 ic (factK rt S σ xs m0 w 12) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 (μ (jOf w 12) g st.data)) st := by
  obtain ⟨pre, cur, A', M, i, p, y, hR, hSt, hp2, hpi, g47, g48, g51, hgt⟩ := hA.p
  obtain ⟨hI, hi1, hil, hlt64, g43, g44, g45⟩ := id hSt
  obtain ⟨hrl, hRL, hlb, hsl⟩ := step_bounds hpre hR
  have hML : M.length = rln cur.length w := hI.1.trans hsl
  have r2 : (ic.envAt k g st.data).regions[2]? = some (g 51, 8) := reg2 rfl
  have hin : InSl 8 xs m0 (g 51) 8 := by
    have := hR.inSl (o := p - 2) (m := 1) (by rw [hlen (by omega) (by omega)]; omega); rw [← g51] at this; exact this
  have hl : LimOk 8 F xs m0 ic g (limOf ic) := lim2 rfl (reg2 rfl) hin
  have l0 : (ic.envAt k g st.data).load 2 0 8 = BitVec.ofNat 64 (M.getD (p - 2) 0) := by
    rw [← hget_lt (y := y) (h := p - 1) (i := i) (show p - 2 < p - 1 by omega) (by omega) (by omega)]
    exact hR.load (q := 0) r2 rfl g51 (by omega) (by rw [hlen (by omega) (by omega)]; omega)
  have hx64 : M.getD (p - 2) 0 < 2 ^ 64 := by
    have := hR.lt64 (i := p - 2) (by rw [hlen (by omega) (by omega)]; omega)
    rwa [hget_lt (by omega) (by omega) (by omega)] at this
  have v48 : (Sym.var 48).eval (ic.envAt k g st.data) = BitVec.ofNat 64 (M.getD i 0) := g48
  have ck := ev_ultN v48 (b := .load 2 0 8) (by rw [ev_load, l0]) hlt64 hx64
  refine At2.walk hp hA (cuts := cutsN) (jt := jt) wIc ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- below: the hole to `p - 2`
    have c1 := hc.1
    dsimp only at c1
    rw [ck, decide_eq_true_eq] at c1
    have hR' := hR.leaf0 hpre hS hA rfl (dS rfl) hm wwIc0 (keepS gIcIb (A := ic) (k := k) (g := g) (d := st.data))
    have k24 : (gOf (σOf ib wIc.S0) (ic.envAt k g st.data)) 24 = g 24 := gEq_ev gIcIb (ic.envAt k g st.data) 24 (.var
        24)
    have k45 : (gOf (σOf ib wIc.S0) (ic.envAt k g st.data)) 45 = g 45 := gEq_ev gIcIb (ic.envAt k g st.data) 45 (.var
        45)
    have hSt' : Step (rln cur.length w) (src cur w) M i (gOf (σOf ib wIc.S0) (ic.envAt k g st.data)) :=
      ⟨hI, hi1, hil, hlt64, by rw [show (gOf (σOf ib wIc.S0) (ic.envAt k g st.data)) 43 = g 43 from gEq_ev gIcIb
          (ic.envAt k g st.data) 43 (.var 43), k24]; exact g43,
        by rw [show (gOf (σOf ib wIc.S0) (ic.envAt k g st.data)) 44 = g 44 from gEq_ev gIcIb (ic.envAt k g st.data) 44
            (.var 44), k24]; exact g44, k45.trans g45⟩
    have e47 : (gOf (σOf ib wIc.S0) (ic.envAt k g st.data)) 47 = BitVec.ofNat 64 (8 * (p - 1)) := by
      rw [gEq_ev gIcIb (ic.envAt k g st.data) 47 p8, p8, ev_add]
      exact (congrArg (BitVec.ofNat 64 m8 + ·) g47).trans (m8_add (by omega))
    have e50 : (gOf (σOf ib wIc.S0) (ic.envAt k g st.data)) 50 = (gOf (σOf ib wIc.S0) (ic.envAt k g
        st.data)) 24 + BitVec.ofNat 64 (8 * (p - 1)) := by
      rw [gEq_ev gIcIb (ic.envAt k g st.data) 50 (.bin .add .W64 (.var 24) p8), ev_add, p8, ev_add, k24]
      exact congrArg (g 24 + ·) ((congrArg (BitVec.ofNat 64 m8 + ·) g47).trans (m8_add (by omega)))
    have hin' := hR'.inSl (o := p - 1) (m := 1) (by rw [hR'.rlen]; omega)
    rw [← e50] at hin'
    have hP : PIb rt S σ xs m0 w (gOf (σOf ib wIc.S0) (ic.envAt k g st.data)) st'.data :=
      ⟨pre, cur, A', M, i, p - 1, y, hR', hSt', by omega, by omega, e47, (gEq_ev gIcIb (ic.envAt k g st.data) 48 (.var
          48)).trans g48,
        by rw [gEq_ev gIcIb (ic.envAt k g st.data) 49 (.load 2 0 8), ev_load, l0, show p - 1 - 1 = p - 2 by omega],
        e50, by rw [show p - 1 - 1 = p - 2 by omega]; exact c1, hgt⟩
    have hal : (Sym.bin .add .W64 (.var 24) (.var 47)).eval (ib.envAt k (gOf (σOf ib wIc.S0) (ic.envAt k g st.data))
        st'.data) =
        (gOf (σOf ib wIc.S0) (ic.envAt k g st.data)) 50 + BitVec.ofInt 64 0 := by
      show (gOf (σOf ib wIc.S0) (ic.envAt k g st.data)) 24 + (gOf (σOf ib wIc.S0) (ic.envAt k g st.data)) 47 = _
      rw [e50, e47, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hAt := to_s1 (B := ib) (Sy := wIc.S0) hpre hS hA rfl rfl rfl (dS rfl) hm hpc okIcIb hl rfl rfl rfl rfl rfl rfl
      (by decide) hin' hal hP
    refine .done _ (Next.to w 11 (by decide) hAt ?_)
    rw [μ_jOf w (by decide)]
    simp only [rk, inner, k45, g45, e47, g47, toNat8 (show 8 * i < 2 ^ 64 by omega),
      toNat8 (show 8 * p < 2 ^ 64 by omega), toNat8 (show 8 * (p - 1) < 2 ^ 64 by omega)]
    omega
  · -- not below: `tmp` into the hole at `p - 1`
    have c1 := hc.1
    dsimp only at c1
    rw [ck, decide_eq_false_iff_not] at c1
    have hR' := hR.leaf0 hpre hS hA rfl (dS rfl) hm wwIc1 (keepS gIcIe (A := ic) (k := k) (g := g) (d := st.data))
    have k24 : (gOf (σOf ie wIc.S1) (ic.envAt k g st.data)) 24 = g 24 := gEq_ev gIcIe (ic.envAt k g st.data) 24 (.var
        24)
    have k45 : (gOf (σOf ie wIc.S1) (ic.envAt k g st.data)) 45 = g 45 := gEq_ev gIcIe (ic.envAt k g st.data) 45 (.var
        45)
    have hSt' : Step (rln cur.length w) (src cur w) M i (gOf (σOf ie wIc.S1) (ic.envAt k g st.data)) :=
      ⟨hI, hi1, hil, hlt64, by rw [show (gOf (σOf ie wIc.S1) (ic.envAt k g st.data)) 43 = g 43 from gEq_ev gIcIe
          (ic.envAt k g st.data) 43 (.var 43), k24]; exact g43,
        by rw [show (gOf (σOf ie wIc.S1) (ic.envAt k g st.data)) 44 = g 44 from gEq_ev gIcIe (ic.envAt k g st.data) 44
            (.var 44), k24]; exact g44, k45.trans g45⟩
    have e52 : (gOf (σOf ie wIc.S1) (ic.envAt k g st.data)) 52 = (gOf (σOf ie wIc.S1) (ic.envAt k g
        st.data)) 24 + BitVec.ofNat 64 (8 * (p - 1)) := by
      rw [gEq_ev gIcIe (ic.envAt k g st.data) 52 (.bin .add .W64 (.var 24) p8), ev_add, p8, ev_add, k24]
      exact congrArg (g 24 + ·) ((congrArg (BitVec.ofNat 64 m8 + ·) g47).trans (m8_add (by omega)))
    have hin' := hR'.inSl (o := p - 1) (m := 1) (by rw [hR'.rlen]; omega)
    rw [← e52] at hin'
    have hP : PIe rt S σ xs m0 w (gOf (σOf ie wIc.S1) (ic.envAt k g st.data)) st'.data :=
      ⟨pre, cur, A', M, i, p - 1, y, hR', hSt', by omega, e52, (gEq_ev gIcIe (ic.envAt k g st.data) 48 (.var 48)).trans
          g48,
        fun _ => by rw [show p - 1 - 1 = p - 2 by omega]; exact Nat.le_of_not_lt c1, hgt⟩
    have hAt := to_s1 (B := ie) (Sy := wIc.S1) hpre hS hA rfl rfl rfl (dS rfl) hm hpc okIcIe hl rfl rfl rfl rfl rfl rfl
      (by decide) hin' (by rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl) hP
    refine .done _ (Next.to w 13 (by decide) hAt ?_)
    rw [μ_jOf w (by decide)]
    simp only [rk, inner, k45, g45, g47, toNat8 (show 8 * i < 2 ^ 64 by omega),
      toNat8 (show 8 * p < 2 ^ 64 by omega)]
    omega


/-- **`tmp` into the hole**: step `i` done; the next step or the region done. -/
theorem ie_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F k S σ xs m0 ie (factK rt S σ xs m0 w 13) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 (μ (jOf w 13) g st.data)) st := by
  obtain ⟨pre, cur, A', M, i, h, y, hR, hSt, hhi, g52, g48, hlo, hgt⟩ := hA.p
  obtain ⟨hI, hi1, hil, hlt64, g43, g44, g45⟩ := id hSt
  obtain ⟨hrl, hRL, hlb, hsl⟩ := step_bounds hpre hR
  have hML : M.length = rln cur.length w := hI.1.trans hsl
  have r2 : (ie.envAt k g st.data).regions[2]? = some (g 52, 8) := reg2 rfl
  have hin : InSl 8 xs m0 (g 52) 8 := by
    have := hR.inSl (o := h) (m := 1) (by rw [hlen hhi (by omega)]; omega); rw [← g52] at this; exact this
  have hl : LimOk 8 F xs m0 ie g (limOf ie) := lim2 rfl (reg2 rfl) hin
  have hI' := ins_step (key := id) (h := h) (by omega) hI hhi hlo hgt
  -- the leaf's store: `tmp` into the hole
  have put : ∀ {st' : MachineState}, Match (ie.envAt k g st.data) wIe.S0 st'.data → ∀ {g' : Nat → BitVec 64},
      (∀ j ∈ [20, 21, 40, 41, 42, 24], g' j = g j) →
      Rg rt S σ xs m0 g' st'.data w pre cur A' (holeAt M h i (M.getD i 0)) := by
    intro st' hm g' keep
    have hu := usize_write hm.mem r2 (o := 0) (by omega) (word_of wrIe)
    have hx : ((Sym.var 48).eval (ie.envAt k g st.data)).toNat = M.getD i 0 := by
      show (g 48).toNat = _; rw [g48, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64]
    rw [hx] at hu
    have hy : ElemsAt UsizeAt 8 st'.data.dmem (g 24 + BitVec.ofNat 64 (8 * h)) [M.getD i 0] := fun j hj => by
      obtain rfl : j = 0 := by simp at hj; omega
      show UsizeAt _ (off (g 24 + BitVec.ofNat 64 (8 * h)) (8 * 0)) _
      rw [← g52]; exact hu
    have hR' := hR.leafW hpre hS hA rfl (dS rfl) hm (o := h) (m := 1) (by exact ww_of_edgeOk2 okIeN20)
      (by rw [hlen hhi (by omega)]; omega) (by rw [← g52]; exact r2) (by exact hl) rfl hy keep
    rwa [hole_put hhi (by omega)] at hR'
  have hM'l : (holeAt M h i (M.getD i 0)).length = rln cur.length w := by rw [hlen hhi (by omega)]; exact hML
  have ce := c_last (E := (ie.envAt k g st.data)) (i := i) (len := rln cur.length w) g44 g43 (by omega) (by omega)
  refine At2.walk hp hA (cuts := cutsN) (jt := jt) wIe ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the region done
    have c1 := hc.1
    dsimp only at c1
    rw [ce, decide_eq_true_eq] at c1
    have hR' := put hm (keepS gIeN20 (A := ie) (k := k) (g := g) (d := st.data))
    rw [c1, ← hsl] at hI'
    obtain ⟨hp', hs'⟩ := ins_done hI'
    exact .done _ (Next.to w 14 (by decide) (to_sn (B := n20) (Sy := wIe.S0) hpre hS hA rfl rfl rfl (dS rfl) hm hpc
      okIeN20 hl rfl rfl rfl rfl rfl rfl ⟨pre, cur, A', _, hR', hp', hs'⟩) (μ_rk (by decide) (by decide) _ _ _))
  · -- the next step
    have c1 := hc.1
    dsimp only at c1
    rw [ce, decide_eq_false_iff_not] at c1
    have hR' := put hm (keepS gIeIa (A := ie) (k := k) (g := g) (d := st.data))
    have k24 : (gOf (σOf ia wIe.S0) (ie.envAt k g st.data)) 24 = g 24 := gEq_ev gIeIa (ie.envAt k g st.data) 24 (.var
        24)
    obtain ⟨hSt', e46, e44⟩ := step_next hSt hI' (by omega) (hR'.lt64 (by rw [hM'l]; omega)) k24
      (gEq_ev gIeIa (ie.envAt k g st.data) 43 (.var 43))
      (by rw [gEq_ev gIeIa (ie.envAt k g st.data) 44 (.bin .add .W64 (.lit 8) (.var 44)), ev_add]; rfl)
      (by rw [gEq_ev gIeIa (ie.envAt k g st.data) 45 (.bin .add .W64 (.lit 8) (.var 45)), ev_add]; rfl)
      (by
        rw [gEq_ev gIeIa (ie.envAt k g st.data) 46 (.bin .add .W64 (.bin .add .W64 (.lit 8) (.var 44)) (.lit m8)),
          ev_add, ev_add]
        rfl)
    have hin' := hR'.inSl (o := i + 1 - 1) (m := 2) (by rw [hR'.rlen]; omega)
    rw [← e46] at hin'
    have hP : PIa rt S σ xs m0 w (gOf (σOf ia wIe.S0) (ie.envAt k g st.data)) st'.data :=
      ⟨pre, cur, A', _, i + 1, hR', hSt', e46⟩
    have hAt := to_s1 (B := ia) (Sy := wIe.S0) hpre hS hA rfl rfl rfl (dS rfl) hm hpc okIeIa hl rfl rfl rfl rfl rfl rfl
      (by decide) hin' e44 hP
    refine .done _ (Next.to w 10 (by decide) hAt ?_)
    rw [μ_jOf w (by decide)]
    simp only [rk, inner, hSt'.2.2.2.2.2.2, g45, toNat8 (show 8 * (i + 1) < 2 ^ 64 by omega),
      toNat8 (show 8 * i < 2 ^ 64 by omega)]
    omega


/-- **After a region**: below `18` elements to the return; after the first half the second's presort; after the
second the merge. -/
theorem n20_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S)
    (hA : AtQ 8 F k S σ xs m0 n20 (factK rt S σ xs m0 w 14) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 (μ (jOf w 14) g st.data)) st := by
  obtain ⟨pre, cur, A', M, hR, hMp, hMs⟩ := hA.p
  obtain ⟨σc, hrt⟩ := hR.now
  have hlb := len_bound hpre
  have hlen := hR.len
  have hn2 := hR.n2
  have hn32 := hR.n32
  have hl := lim0 (A := n20) (g := g) (xs := xs) (m0 := m0) rfl
  have hl0 : ∀ q ∈ limOf n20, q.1 = 0 ∧ q.2.2 ≤ F := fun q hq => by
    rw [show limOf n20 = [(0, 0, F)] from rfl, List.mem_singleton] at hq; subst hq; exact ⟨rfl, le_rfl⟩
  have v21 : (Sym.var 21).eval (n20.envAt k g st.data) = BitVec.ofNat 64 cur.length := hR.n
  have c18 := ev_ultN v21 (b := .lit 18) (y := 18) rfl (by omega) (by decide)
  -- the region's base `v` itself: the first region
  have c0 : (SBool.cmp .eq .W64 (.var 24) (.var 20)).eval (n20.envAt k g st.data) = decide (rlo cur.length w = 0) := by
    rw [ev_eq]
    show decide (g 24 = g 20) = _
    rw [hR.base, hR.v, off, off]
    have : rlo cur.length w ≤ cur.length := by unfold rlo; split <;> omega
    exact decide_eq_decide.mpr ((off_eq (by omega) (by omega)).trans (by omega))
  have hw0 : rlo cur.length w = 0 ↔ w = false := by
    unfold rlo; cases w <;> simp; have := hR.w18 rfl; omega
  have hlm : (pre ++ A' ++ M ++ cur.drop (rlo cur.length w + rln cur.length w)).length = xs.length := hR.mlen
  refine At2.walk hp hA (cuts := cutsN) (jt := jt) wN20 ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- below `18`: the return
    have c1 := hc.1
    dsimp only at c1
    rw [c18, decide_eq_true_eq] at c1
    have hw : w = false := by cases w; rfl; have := hR.w18 rfl; omega
    subst hw
    have hww := ww_of_edgeOk2 okN20Cr
    obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA rfl (dS rfl) hm hww hl
    have hv := leaf_keep usizeAt_local hpre hS hA rfl hm hww hl0 hlm hR.mem
    have e1 : rln cur.length false = cur.length := by simp [rln, c1]
    have e2 : src cur false = cur := by simp [src, rlo, e1]
    rw [hR.leftN rfl, show rlo cur.length false = 0 from rfl, e1, Nat.zero_add, List.drop_length,
      List.append_nil, List.append_nil] at hv
    rw [e2] at hMp
    exact .done _ (.inl (.inl ⟨_, to_c (B := cr) (Sy := wN20.S0) hpre hS hA rfl rfl rfl (dS rfl) hm hpc okN20Cr hl rfl
        rfl
      rfl rfl (by decide) rfl (h2_nil rfl) (al_nil rfl)
      ⟨(Coarsen.df_leaf hm).trans hR.df, σc, pre, cur, M, hrtf hrt, hv, hR.perm, hR.done, hMp, hMs⟩⟩))
  · -- after the first half: the second's presort
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [c0, decide_eq_true_eq, hw0] at c1
    rw [c18, decide_eq_false_iff_not] at c2
    subst c1
    have hww := ww_of_edgeOk2 okN20N6
    obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA rfl (dS rfl) hm hww hl
    have hv := leaf_keep usizeAt_local hpre hS hA rfl hm hww hl0 hlm hR.mem
    have h1 : rln cur.length false = cur.length / 2 := by simp [rln]; omega
    have h2 : rln cur.length true = cur.length - cur.length / 2 := by simp [rln]; omega
    have e : ∀ j s, (j, s) ∈ [(20, Sym.var 20), (21, .var 21), (40, .var 40), (41, .var 41), (42, .var 42),
        (24, .var 41), (25, .var 42)] → (gOf (σOf n6 wN20.S1) (n20.envAt k g
            st.data)) j = s.eval (n20.envAt k g st.data) := fun j s hj => gEq_ev gN20N6 _ j s hj
    have hR' : Rg rt S σ xs m0 (gOf (σOf n6 wN20.S1) (n20.envAt k g st.data)) st'.data true pre cur M (src cur true) :=
      { now := ⟨σc, hrtf hrt⟩, df := (Coarsen.df_leaf hm).trans hR.df, perm := hR.perm, done := hR.done, n2 := hn2,
        n32 := hn32, w18 := fun _ => by omega,
        left := fun _ => ⟨by
          have : src cur false = cur.take (cur.length / 2) := by simp [src, rlo, h1]
          rw [← this]; exact hMp, hMs⟩, leftN := fun h => absurd h (by decide),
        rlen := src_length fun _ => by omega,
        mem := by
          rw [hR.leftN rfl, List.append_nil, show rlo cur.length false = 0 from rfl, Nat.zero_add, h1] at hv
          rw [show rlo cur.length true = cur.length / 2 from rfl, h2, src, show rlo cur.length true = cur.length / 2
              from rfl,
            h2, List.append_assoc, ← List.drop_drop, List.take_append_drop]
          exact hv,
        v := (e 20 (.var 20) (by simp)).trans hR.v, n := (e 21 (.var 21) (by simp)).trans hR.n,
        h40 := (e 40 (.var 40) (by simp)).trans hR.h40, h41 := (e 41 (.var 41) (by simp)).trans hR.h41,
        h42 := (e 42 (.var 42) (by simp)).trans hR.h42, base := (e 24 (.var 41) (by simp)).trans hR.h41 }
    refine .done _ (Next.to true 0 (by decide) (to_sn (B := n6) (Sy := wN20.S1) hpre hS hA rfl rfl rfl (dS rfl) hm hpc
      okN20N6 hl rfl rfl rfl rfl rfl rfl ⟨pre, cur, M, hR', ?_, trivial⟩) ?_)
    · rw [e 25 (.var 42) (by simp), h2]; exact hR.h42
    · rw [μ_jOf false (by decide)]; simp [rk, inner]
  · -- after the second half: the merge
    have c1 := hc.1
    dsimp only at c1
    have c2 := hc.2.1
    dsimp only at c2
    rw [c0, decide_eq_false_iff_not, hw0, Bool.not_eq_false] at c1
    rw [c18, decide_eq_false_iff_not] at c2
    subst c1
    have hww := ww_of_edgeOk2 okN20T653
    obtain ⟨-, -, hrtf⟩ := leaf_so hpre hS hA rfl (dS rfl) hm hww hl
    have hv := leaf_keep usizeAt_local hpre hS hA rfl hm hww hl0 hlm hR.mem
    have h2 : rln cur.length true = cur.length - cur.length / 2 := by simp [rln]; omega
    have hsrc : src cur true = cur.drop (cur.length / 2) := by
      simp only [src, show rlo cur.length true = cur.length / 2 from rfl, h2]
      exact List.take_of_length_le (by simp only [List.length_drop]; omega)
    rw [show rlo cur.length true = cur.length / 2 from rfl, h2,
      List.drop_of_length_le (l := cur) (i := cur.length / 2 + (cur.length - cur.length / 2)) (by omega),
      List.append_nil] at hv
    rw [hsrc] at hMp
    obtain ⟨hAp, hAs⟩ := hR.left rfl
    have e : ∀ j, (j, Sym.var j) ∈ [(20, Sym.var 20), (21, .var 21), (40, .var 40), (41, .var 41)] → (gOf (σOf t653
        wN20.S1) (n20.envAt k g st.data)) j = g j :=
      fun j hj => gEq_ev gN20T653 _ j (.var j) hj
    exact .done _ (.inl (.inr ⟨_, to_sn (B := t653) (Sy := wN20.S1) hpre hS hA rfl rfl rfl (dS rfl) hm hpc okN20T653 hl
      rfl rfl rfl rfl rfl rfl ⟨(Coarsen.df_leaf hm).trans hR.df, σc, pre, cur, A', M, hrtf hrt, hv, hR.perm, hR.done,
        hAp, hAs, hMp, hMs, hR.w18 rfl, hn32, (e 20 (by simp)).trans hR.v, (e 21 (by simp)).trans hR.n,
        (e 40 (by simp)).trans hR.h40, (e 41 (by simp)).trans hR.h41⟩⟩))

/-! ## The table's steps -/

/-- **Each cut's step**: the small sort's start, each region's presort and insertion. -/
theorem cut_step (hp : Placed code k) (hpre : QsU.Pre rt S L σ xs m0) (hS : F ≤ S) (j : Nat) (g : Nat → BitVec 64)
    (st : MachineState) (hA : AtQ 8 F k S σ xs m0 (node j) (fact rt S σ xs m0 j) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 (μ j g st.data)) st := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact sm_step hp hpre hS hA
  have hc : (j - 1) % 15 < 15 := Nat.mod_lt _ (by decide)
  have hn : node j = kind ((j - 1) % 15) := by simp [node, hj.ne']
  have hf : fact rt S σ xs m0 j = factK rt S σ xs m0 (wOf j) ((j - 1) % 15) := by simp [fact, hj.ne']
  have hμ : μ j g st.data = μ (jOf (wOf j) ((j - 1) % 15)) g st.data := by
    rw [μ_jOf _ hc]; simp [μ, hj.ne']
  rw [hn, hf] at hA
  rw [hμ]
  generalize (j - 1) % 15 = c at hA hc
  generalize wOf j = w at hA
  match c, hc with
  | 0, _ => exact n6_step hp hpre hS hA
  | 1, _ => exact s13_step hp hpre hS hA
  | 2, _ => exact c13a_step hp hpre hS hA
  | 3, _ => exact c13b_step hp hpre hS hA
  | 4, _ => exact c13c_step hp hpre hS hA
  | 5, _ => exact s9_step hp hpre hS hA
  | 6, _ => exact c9a_step hp hpre hS hA
  | 7, _ => exact c9b_step hp hpre hS hA
  | 8, _ => exact c9c_step hp hpre hS hA
  | 9, _ => exact n9_step hp hpre hS hA
  | 10, _ => exact ia_step hp hpre hS hA
  | 11, _ => exact ib_step hp hpre hS hA
  | 12, _ => exact ic_step hp hpre hS hA
  | 13, _ => exact ie_step hp hpre hS hA
  | 14, _ => exact n20_step hp hpre hS hA

end

end

end ProverAsm.Bus.X64.Sort.QsU.Small
