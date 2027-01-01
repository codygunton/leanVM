module

public import ProverAsm.Bus.X64.VFold.G3Walk

/-!
# `vertical::fold`'s task: the second input group's start

`g2_step`: from `g2` (group `2 g` staged at 5632) the identity staged at 7168 and group `2 g + 1`:
rows to `rw3`, groups past the end or copied to `fo`, runs to the search (`f3`, `p3`).
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.ProductsInto (badd bult)
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

omit [Host] in
theorem add1 (n : Nat) : BinOp.apply .add .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = BitVec.ofNat 64 (n + 1) := by
  rw [badd, ← BitVec.ofNat_add]

omit [Host] in
theorem ultN {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    CmpOp.apply .ult .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = decide (a < b) := by
  rw [bult, toNat_of ha, toNat_of hb]

omit [Host] in
theorem onesσ600_low {j : Nat} (hj : j < 600) : (onesσ 600).lookup j = none := by
  rw [onesσ_eq]
  exact lookup_range'_lt 192 600 j hj

/-- `g2`'s edges' `2 g + 1`. -/
theorem y1_eval {g : Nat → BitVec 64} {d : MachineData} {c : Cut2} (hP : Pg2 S inputs dst i m0 g d) :
    y1.eval (c.envAt k g d) = BitVec.ofNat 64 (2 * (g 31).toNat + 1) := by
  show BinOp.apply .add .W64 (g 47) (BitVec.ofNat 64 1) = _
  rw [hP.g47, add1]

/-- `Q3` after an edge from `g2` setting `2 g + 1` and only ghosts below 400. -/
theorem q3_edge {σ : List (Nat × Sym)} (hσ : keeps400 σ = true) (hσ31 : σ.lookup 31 = none)
    (h47 : σ.lookup 47 = some y1) {g : Nat → BitVec 64} {d d' : MachineData} (hP : Pg2 S inputs dst i m0 g d)
    (hPh : Ph S inputs dst i m0 (gOf σ (g2.envAt k g d)) d') : Q3 S inputs dst i m0 (gOf σ (g2.envAt k g d)) d' :=
  q3_of hP hPh (sv_keep hσ31)
    (by show (sv σ 47).eval _ = _; rw [sv, h47, Option.getD_some]; exact y1_eval hP)
    (st1_keep fun q hq => keeps400_lookup hσ hq)

/-- **After the first input group** (`g2`): the identity staged at 7168, then the second input group
`2 g + 1`: rows (to `rw3`), groups past the end (the identity, to `fo`) or copied (to `fo`), or the
search over the input's runs (to `f3` or `p3`). -/
theorem g2_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S)
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) g2
      (fun g d => Pg2 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCX k S inputs dst i m0 X rw3 Prw3 st ∨ AtCX k S inputs dst i m0 X fo Pfo st ∨
      AtCX k S inputs dst i m0 X f3 Pf3 st ∨ AtCX k S inputs dst i m0 X p3 Pp3 st) st := by
  have hP := hA.p.1
  have hx := hA.p.2
  obtain ⟨ht3, h31, -, -, -, -, -, -, l0, -, l16, -, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨hrs, hw, -, hlen⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  let env := g2.envAt k g st.data
  set x := (g 31).toNat with hxd
  have hl64 : (tOnes inputs i).length < 2 ^ 64 := by omega
  have hy := y1_eval (k := k) (c := g2) hP
  have hnc0 : (tOnes inputs i).length = 0 →
      Vertical.covered (tOnes inputs i) (16 * (2 * x + 1)) (16 * (2 * x + 1) + 16) = false := fun h => by
    rw [List.eq_nil_of_length_eq_zero h]; rfl
  have hult : ∀ {n : Nat}, n < 2 ^ 64 →
      CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 47) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 n) =
        decide (2 * x + 1 < n) := fun hn => by
    rw [hP.g47, add1, ultN (by omega) hn]
  have hst1 : ∀ {G : Nat → BitVec 64}, (∀ q < 192, G (400 + q) = g (400 + q)) → G 31 = g 31 →
      groupOf (stG G 400) = (vIn inputs (task inputs i).1).get (2 * (G 31).toNat) := fun hG h31' => by
    rw [h31', ← hP.st]
    congr 1
    funext v kk jj
    exact hG _ (by omega)
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wG2 ⟨trivial, trivial, rfl, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- rows
    have c1 := hc.1
    have c2 := hc.2.1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = true at c1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 46) (g 46)) (BitVec.ofNat 64 0) = true at c2
    rw [l0] at c1
    rw [hP.rc, zero_cond hl64, decide_eq_true_eq] at c2
    obtain ⟨v, hv⟩ := tag_rows _ c1
    obtain ⟨r48, r49⟩ := rows_of hpre hS rfl rfl rfl hA hP.toPh (σ := σG3R) rfl rfl hv
    exact .done _ (.inl (to_loop hpre hS rfl rfl rfl hA hP.toPh (σ := σG3R) (by decide) rfl (keepsM_none (by decide)) rfl rfl rfl
      g2_rw.1 g2_rw.2 hm hpc hX hx fun hPh =>
        { toQ3 := q3_edge (by decide) rfl rfl hP hPh,
          nc := by rw [show gOf σG3R env 31 = g 31 from sv_keep rfl]; exact hnc0 c2,
          rows := ⟨v, hv, r48, r49⟩ }))
  · -- groups past the end
    have c1 := hc.1
    have c2 := hc.2.1
    have c3 := hc.2.2.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 47) (BitVec.ofNat 64 1)) (env.load 14 16 8)) = true at c1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = false at c2
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 46) (g 46)) (BitVec.ofNat 64 0) = true at c3
    rw [l0] at c2
    obtain ⟨gs, hd⟩ := tag_groups _ c2
    obtain ⟨e, hs64⟩ := groups_size hpre hd
    rw [l16, e, hult hs64, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    rw [hP.rc, zero_cond hl64, decide_eq_true_eq] at c3
    have k31 : gOf (onesσ 600) env 31 = g 31 := sv_keep (onesσ600_low (by decide))
    exact .done _ (.inr (.inl (to_loop hpre hS rfl rfl rfl hA hP.toPh (σ := onesσ 600)
      (fun j hj => onesσ600_low (by omega)) (onesσ600_low (by decide))
      (fun j hj => onesσ600_low (by omega)) rfl rfl rfl g2_past.1 g2_past.2 hm hpc hX hx
      fun hPh =>
        { toPh := hPh,
          st1 := hst1 (fun q hq => sv_keep (onesσ600_low (by omega))) k31,
          st2 := by
            rw [stG_ones (fun q hq => onesσ_res 600 hq) hP.one, k31]
            exact (get_past hd (hnc0 c3) (by omega)).symm })))
  · -- groups: the copy
    have c1 := hc.1
    have c2 := hc.2.1
    have c3 := hc.2.2.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 47) (BitVec.ofNat 64 1)) (env.load 14 16 8)) = false at c1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = false at c2
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 46) (g 46)) (BitVec.ofNat 64 0) = true at c3
    rw [l0] at c2
    obtain ⟨gs, hd⟩ := tag_groups _ c2
    obtain ⟨e, hs64⟩ := groups_size hpre hd
    rw [l16, e, hult hs64, Bool.not_eq_false', decide_eq_true_eq] at c1
    rw [hP.rc, zero_cond hl64, decide_eq_true_eq] at c3
    obtain ⟨rdi, rdx, rsp, rsi⟩ := g2_regs
    exact Eventually.monoR (copy_grp (B := fo) (P' := Pfo S inputs dst i m0) hpre hS hcpy hSm rfl rfl rfl rfl hA
      hP.toPh hm hpc (o := 7168) (b := 600) (by decide) (by decide) rdi rdx rsp rsi hy (σ := [])
      (fun _ _ => rfl) rfl (fun _ _ => rfl) rfl rfl rfl g2_cpy.1 g2_cpy.2 hd (hnc0 c3) c1 hX hx
      fun G d hPh hG hst =>
        { toPh := hPh, st1 := hst1 (fun q hq => hG _ (by omega)) (hG 31 (by decide)),
          st2 := by rw [hG 31 (by decide)]; exact hst })
      fun _ h => .inr (.inl h)
  · -- one run: the last probe
    have c1 := hc.1
    have c2 := hc.2.1
    change CmpOp.apply .eq .W64 (g 46) (BitVec.ofNat 64 1) = true at c1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 46) (g 46)) (BitVec.ofNat 64 0) = false at c2
    rw [hP.rc, one_cond hl64, decide_eq_true_eq] at c1
    let G := gOf σG3F env
    have G44 : G 44 = off (ibuf m0 (task inputs i).1) (16 * 0) := by
      show BinOp.apply .add .W64 (g 37) (BitVec.ofNat 64 0) = _
      rw [badd, hP.rb]
    have hobj := (rng_obj hrs hw (j := 0) (by omega)).1
    rw [← G44] at hobj
    have hinv := bs_init (l := tOnes inputs i) (16 * (2 * x + 1)) (by omega)
    rw [c1] at hinv
    have G38 : G 38 = BitVec.ofNat 64 (16 * (2 * x + 1)) := by
      show BinOp.apply .shl .W64 (y1.eval env) (BitVec.ofNat 64 4) = _
      rw [hy, ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), shl4 (by omega)]
    exact .done _ (.inr (.inr (.inl (to_run hpre hS rfl rfl rfl hA hP.toPh (σ := σG3F) (by decide) rfl (keepsM_none (by decide)) (n := 16)
      (by decide) rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl hobj g2_last.1 g2_last.2 hm hpc hX hx
      fun hPh =>
        { toQ3 := q3_edge (by decide) rfl rfl hP hPh,
          toLast := ⟨hP.rb, by rw [show gOf σG3F env 31 = g 31 from sv_keep rfl]; exact G38, hinv, rfl, G44⟩ }))))
  · -- runs: the probe
    have c1 := hc.1
    have c2 := hc.2.1
    change CmpOp.apply .eq .W64 (g 46) (BitVec.ofNat 64 1) = false at c1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 46) (g 46)) (BitVec.ofNat 64 0) = false at c2
    rw [hP.rc, one_cond hl64, decide_eq_false_iff_not] at c1
    rw [hP.rc, zero_cond hl64, decide_eq_false_iff_not] at c2
    let G := gOf σG3P env
    let n := (tOnes inputs i).length
    have hh : h46S.eval env = BitVec.ofNat 64 (n / 2) := by
      show BinOp.apply .shr .W64 (g 46) (BitVec.ofNat 64 1) = _
      rw [ProverAsm.Bus.X64.ProductsInto.bshr _ (by decide), hP.rc, shr1 (by omega)]
    have h16 : BinOp.apply .shl .W64 (h46S.eval env) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * (n / 2)) := by
      rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), hh, shl4 (by omega)]
    have e41 : (G 41).toNat = n := by
      show (g 46).toNat = _
      rw [hP.rc]; exact toNat_of (by omega)
    have G44 : G 44 = off (ibuf m0 (task inputs i).1) (16 * (n / 2)) := by
      show BinOp.apply .add .W64 (g 37) (BinOp.apply .shl .W64 (h46S.eval env) (BitVec.ofNat 64 4)) = _
      rw [badd, hP.rb, h16]
    have hobj := (rng_obj hrs hw (j := n / 2) (by omega)).1
    rw [← G44] at hobj
    have G38 : G 38 = BitVec.ofNat 64 (16 * (2 * x + 1)) := by
      show BinOp.apply .shl .W64 (y1.eval env) (BitVec.ofNat 64 4) = _
      rw [hy, ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), shl4 (by omega)]
    exact .done _ (.inr (.inr (.inr (to_run hpre hS rfl rfl rfl hA hP.toPh (σ := σG3P) (by decide) rfl (keepsM_none (by decide)) (n := 16)
      (by decide) rfl rfl (by decide +kernel) (by decide +kernel) rfl rfl rfl hobj g2_probe.1 g2_probe.2 hm hpc hX hx
      fun hPh =>
        { toQ3 := q3_edge (by decide) rfl rfl hP hPh,
          toProbe := ⟨hP.rb, by rw [show gOf σG3P env 31 = g 31 from sv_keep rfl]; exact G38,
            by rw [e41]; exact bs_init _ (by omega), by rw [e41]; omega,
            by rw [e41]; exact hh, by rw [e41]; exact (Nat.zero_add _).symm ▸ hh,
            by rw [e41]; exact (Nat.zero_add _).symm ▸ h16, by rw [e41]; exact (Nat.zero_add _).symm ▸ G44⟩ }))))

end

end

end ProverAsm.Bus.X64.VFold
