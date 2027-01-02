module

public import ProverAsm.Bus.X64.VFold.N9State
public meta import ProverAsm.Bus.X64.VFold.N9State
public import ProverAsm.Bus.X64.VFold.Call
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
public meta import ProverAsm.Bus.X64.VFold.Call
public meta import ProverAsm.Bus.X64.VFold.Local
import ProverAsm.Heavy

/-!
# `vertical::fold`'s task: the first input group, the group not covered

At `n9` the code stages the identity at 5632 and asks for `inputs[t].get(2 g)`: the input's runs
empty, rows go to `rw2` (`to_rw2`), groups past the end keep the identity (`to_g2_ones`), the others
are copied (`memcpy`, `copy_g2`); runs, their search (`n9_probe`, `n9_last`). The edges to `rw2`
and `g2` hold from any loop's cut, as the search's `f2` and `e2` also take them.

The staged group is a cut's words (`sgW`), ghosts from 400: `groupOf (stG g 400)`.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

sym_walk wN9 := run code jumpTargets cuts n9.i n9.S

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- `n9`'s leaf to the probe `p2`: more than one run. -/
theorem n9_probe (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState} {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X)
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) n9 (fun g d => Pn9 S inputs dst i m0 g d ∧ X g d) g st)
    (hm : Match (n9.envAt k g st.data) wN9.S3 st'.data) (hpc : st'.pc = Host.addrOf (k + p2.i))
    (hl2 : 1 < (tOnes inputs i).length) :
    AtCX k S inputs dst i m0 X p2 Pp2 st' := by
  have hP := hA.p.1
  obtain ⟨-, h31, h21, h17, h5, h30, hM', hk, -, -, -, l24, l32⟩ := stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh
  obtain ⟨hrs, hw, -, hlen⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  change _ = BitVec.ofNat 64 (tOnes inputs i).length at l32
  let env := n9.envAt k g st.data
  let G := gOf σN9P env
  let n := (tOnes inputs i).length
  have hh : hlf2S.eval env = BitVec.ofNat 64 (n / 2) := by
    show BinOp.apply .shr .W64 (env.load 14 32 8) (BitVec.ofNat 64 1) = _
    rw [ProverAsm.Bus.X64.ProductsInto.bshr _ (by decide), l32, shr1 (by omega)]
  have h16 : BinOp.apply .shl .W64 (hlf2S.eval env) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * (n / 2)) := by
    rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), hh, shl4 (by omega)]
  have e41 : (G 41).toNat = n := by
    show (env.load 14 32 8).toNat = _
    rw [l32]; exact toNat_of (by omega)
  have G44 : G 44 = off (ibuf m0 (task inputs i).1) (16 * (n / 2)) := by
    show BinOp.apply .add .W64 (env.load 14 24 8) (BinOp.apply .shl .W64 (hlf2S.eval env) (BitVec.ofNat 64 4)) = _
    rw [ProverAsm.Bus.X64.ProductsInto.badd, l24, h16]
  have hobj := (rng_obj hrs hw (j := n / 2) (by omega)).1
  rw [← G44] at hobj
  refine ⟨_, hA.next (B := p2) (H' := Hv inputs dst i m0) (P' := fun G d => Pp2 S inputs dst i m0 G d ∧ X G d)
    hm hpc (σ := σN9P) (p := 15) (lim := dirtyB) (by decide +kernel)
    (fresh_one hpre hS rfl rfl (by decide +kernel) rfl (by decide) (by decide +kernel) (hk hm) hP.loc hP.ret
      h17 h5 rfl (by decide) hobj)
    (alias_one rfl rfl hP.ret rfl rfl)
    (bounds_loop hpre (c := p2) (k := k) (G := G) (d := st'.data) rfl rfl hP.loc h21
      (by rw [Env.base_eq (show (p2.envAt k G st'.data).regions[11]? = some (g 26, 192) from rfl)];
          exact hP.chal) h30)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨{toPh := hP.toPh.keep (hM' hm (by decide +kernel)) ((hm.df).trans hP.df)
        (fun j hj => gOf_keep n9 σN9P (by interval_cases j <;> rfl)) rfl,
      toProbe := ⟨l24, ?_, by rw [e41]; exact bs_init _ (by omega), by rw [e41]; exact hl2,
        by rw [e41]; exact hh, by rw [e41]; exact (Nat.zero_add _).symm ▸ hh,
        by rw [e41]; exact (Nat.zero_add _).symm ▸ h16, by rw [e41]; exact (Nat.zero_add _).symm ▸ G44⟩,
      rc := l32,
      g47 := by
        show BinOp.apply .add .W64 (g 31) (g 31) = BitVec.ofNat 64 (2 * (g 31).toNat)
        exact dbl_eval _ }, x_next hpre hS rfl hA hP.loc hm (by decide +kernel) (by decide) hX hA.p.2⟩⟩
  show BinOp.apply .shl .W64 (g 31) (BitVec.ofNat 64 5) = _
  rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), shl5v _ (by omega), gOf_keep n9 σN9P rfl]

/-- `n9`'s leaf to the last probe `f2`: one run. -/
theorem n9_last (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState} {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X)
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) n9 (fun g d => Pn9 S inputs dst i m0 g d ∧ X g d) g st)
    (hm : Match (n9.envAt k g st.data) wN9.S4 st'.data) (hpc : st'.pc = Host.addrOf (k + f2.i))
    (hl1 : (tOnes inputs i).length = 1) :
    AtCX k S inputs dst i m0 X f2 Pf2 st' := by
  have hP := hA.p.1
  obtain ⟨-, h31, h21, h17, h5, h30, hM', hk, -, -, -, l24, l32⟩ := stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh
  obtain ⟨hrs, hw, -, -⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  let env := n9.envAt k g st.data
  let G := gOf σN9F env
  have G44 : G 44 = off (ibuf m0 (task inputs i).1) (16 * 0) := by
    show BinOp.apply .add .W64 (env.load 14 24 8) (BitVec.ofNat 64 0) = _
    rw [ProverAsm.Bus.X64.ProductsInto.badd, l24]
  have hobj := (rng_obj hrs hw (j := 0) (by omega)).1
  rw [← G44] at hobj
  have hinv := bs_init (l := tOnes inputs i) (16 * (2 * (g 31).toNat)) (by omega)
  rw [hl1] at hinv
  refine ⟨_, hA.next (B := f2) (H' := Hv inputs dst i m0) (P' := fun G d => Pf2 S inputs dst i m0 G d ∧ X G d)
    hm hpc (σ := σN9F) (p := 15) (lim := dirtyB) (by decide +kernel)
    (fresh_one hpre hS rfl rfl (by decide +kernel) rfl (by decide) (by decide +kernel) (hk hm) hP.loc hP.ret
      h17 h5 rfl (by decide) hobj)
    (alias_one rfl rfl hP.ret rfl rfl)
    (bounds_loop hpre (c := f2) (k := k) (G := G) (d := st'.data) rfl rfl hP.loc h21
      (by rw [Env.base_eq (show (f2.envAt k G st'.data).regions[11]? = some (g 26, 192) from rfl)];
          exact hP.chal) h30)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨{toPh := hP.toPh.keep (hM' hm (by decide +kernel)) ((hm.df).trans hP.df)
        (fun j hj => gOf_keep n9 σN9F (by interval_cases j <;> rfl)) rfl,
      toLast := ⟨l24, ?_, hinv, rfl, G44⟩,
      rc := l32,
      g47 := by
        show BinOp.apply .add .W64 (g 31) (g 31) = BitVec.ofNat 64 (2 * (g 31).toNat)
        exact dbl_eval _ }, x_next hpre hS rfl hA hP.loc hm (by decide +kernel) (by decide) hX hA.p.2⟩⟩
  show BinOp.apply .shl .W64 (g 31) (BitVec.ofNat 64 5) = _
  rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), shl5v _ (by omega), gOf_keep n9 σN9F rfl]

/-- `n9`'s leaf to the rows' path. -/
theorem n9_rows (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState} {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X)
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) n9 (fun g d => Pn9 S inputs dst i m0 g d ∧ X g d) g st)
    (hm : Match (n9.envAt k g st.data) wN9.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + rw2.i))
    {v : Array E} (hd : (vIn inputs (task inputs i).1).data = .rows v)
    (hl : (vIn inputs (task inputs i).1).ones = []) :
    AtCX k S inputs dst i m0 X rw2 Prw2 st' :=
  to_rw2 hpre hS rfl rfl rfl hA hA.p.1.toPh (σ := σN9R) (by decide) rfl (keepsM_none (by decide)) (dbl_eval _)
    (stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh).2.2.2.2.2.2.2.2.2.2.2.1
    (stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh).2.2.2.2.2.2.2.2.2.2.2.2 rfl rfl
    (by decide +kernel) (by decide +kernel) hm hpc hX hA.p.2 (by rw [tOnes, hl]; rfl) hd

/-- `n9`'s leaf past the input's groups: the identity staged. -/
theorem n9_past (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState} {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X)
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) n9 (fun g d => Pn9 S inputs dst i m0 g d ∧ X g d) g st)
    (hm : Match (n9.envAt k g st.data) wN9.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + g2.i))
    {gs : Array (Option Vertical.Group)} (hd : (vIn inputs (task inputs i).1).data = .groups gs)
    (hl : (vIn inputs (task inputs i).1).ones = []) (hg : gs.size ≤ 2 * (g 31).toNat) :
    AtCX k S inputs dst i m0 X g2 Pg2 st' :=
  to_g2_ones hpre hS rfl rfl rfl hA hA.p.1.toPh (s47 := g2S) (s37 := .load 14 24 8) (s46 := .load 14 32 8)
    (dbl_eval _) (stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh).2.2.2.2.2.2.2.2.2.2.2.1
    (stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh).2.2.2.2.2.2.2.2.2.2.2.2 (by decide +kernel) (by decide +kernel)
    hm hpc hX hA.p.2 (get_past hd (by rw [hl]; rfl) hg)

omit [Host] in
theorem n9C_ok : callOk2 σN9C [] (resS 5632 400) n9 g2 15 wN9.S2 dirtyC [(8, 5632, 5632 + 1536)] [] = true := by
  heavy_decide

/-- `n9`'s leaf to `memcpy`: the input's group `2 g`, copied to 5632, at `g2`. -/
theorem n9_copy (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {Sm : Nat}
    (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState} {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X)
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) n9 (fun g d => Pn9 S inputs dst i m0 g d ∧ X g d) g st)
    (hm : Match (n9.envAt k g st.data) wN9.S2 st'.data)
    (hpc : Stop.Ok (n9.envAt k g st.data) k st' (.call "memcpy" g2.i))
    {gs : Array (Option Vertical.Group)} (hd : (vIn inputs (task inputs i).1).data = .groups gs)
    (hl : (vIn inputs (task inputs i).1).ones = []) (hg : 2 * (g 31).toNat < gs.size) :
    Eventually C.tr (fun st2 => AtCX k S inputs dst i m0 X g2 Pg2 st2) st' :=
  copy_g2 hpre hS hcpy hSm rfl rfl rfl rfl hA hA.p.1.toPh hm hpc rfl rfl rfl (y := g2S) rfl (dbl_eval _) (σ := σN9C)
    (fun j _ a b c => by
      rw [σN9C, List.lookup_cons, show (j == 47) = false from beq_false_of_ne a, List.lookup_cons,
        show (j == 37) = false from beq_false_of_ne b, List.lookup_cons, show (j == 46) = false from beq_false_of_ne c]
      rfl)
    (dbl_eval _) (stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh).2.2.2.2.2.2.2.2.2.2.2.1
    (stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh).2.2.2.2.2.2.2.2.2.2.2.2 n9C_ok n9C_cv hd (by rw [tOnes, hl]; rfl) hg hX hA.p.2

/-- **The group not covered** (`n9`): the identity staged, then the first input group: rows (to
`rw2`), groups past the end (the identity, to `g2`) or copied (to `g2`), or the search over the
input's runs (to `p2` or `f2`). -/
theorem n9_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S) {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) n9 (fun g d => Pn9 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCX k S inputs dst i m0 X rw2 Prw2 st ∨
      AtCX k S inputs dst i m0 X g2 Pg2 st ∨ AtCX k S inputs dst i m0 X p2 Pp2 st ∨
      AtCX k S inputs dst i m0 X f2 Pf2 st) st := by
  obtain ⟨ht3, h31, -, -, -, -, -, -, l0, -, l16, -, l32⟩ := stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh
  obtain ⟨-, -, -, hlen⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  obtain ⟨⟨-, hdat, -⟩, -, -⟩ := input_at hpre ht3
  let env := n9.envAt k g st.data
  have hl64 : (tOnes inputs i).length < 2 ^ 64 := by omega
  have hsz : ∀ {gs : Array (Option Vertical.Group)}, (vIn inputs (task inputs i).1).data = .groups gs →
      dlenOf (vIn inputs (task inputs i).1) = gs.size ∧ gs.size < 2 ^ 64 := fun hd => by
    rw [hd] at hdat
    obtain ⟨-, p, -, -, hnw, -⟩ := hdat
    unfold NoWrap at hnw
    refine ⟨by unfold dlenOf; rw [hd], by omega⟩
  have hult : ∀ {n : Nat}, n < 2 ^ 64 →
      CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 31) (g 31)) (BitVec.ofNat 64 n) =
        decide (2 * (g 31).toNat < n) := fun hn => by
    rw [dbl_eval, ProverAsm.Bus.X64.ProductsInto.bult, toNat_of (by omega), toNat_of hn]
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wN9 ⟨trivial, trivial, rfl, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- rows
    have c1 := hc.1
    have c2 := hc.2.1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = true at c1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 14 32 8) (env.load 14 32 8))
      (BitVec.ofNat 64 0) = true at c2
    rw [l0] at c1
    rw [l32, zero_cond hl64, decide_eq_true_eq] at c2
    obtain ⟨v, hv⟩ := tag_rows _ c1
    exact .done _ (.inl (n9_rows hpre hS hX hA hm hpc hv (List.eq_nil_of_length_eq_zero c2)))
  · -- groups, past the end
    have c1 := hc.1
    have c2 := hc.2.1
    have c3 := hc.2.2.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 31) (g 31)) (env.load 14 16 8)) = true at c1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = false at c2
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 14 32 8) (env.load 14 32 8))
      (BitVec.ofNat 64 0) = true at c3
    rw [l0] at c2
    obtain ⟨gs, hd⟩ := tag_groups _ c2
    obtain ⟨e, hs64⟩ := hsz hd
    rw [l16, e, hult hs64, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    rw [l32, zero_cond hl64, decide_eq_true_eq] at c3
    exact .done _ (.inr (.inl (n9_past hpre hS hX hA hm hpc hd (List.eq_nil_of_length_eq_zero c3) (by omega))))
  · -- groups: the copy
    have c1 := hc.1
    have c2 := hc.2.1
    have c3 := hc.2.2.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 31) (g 31)) (env.load 14 16 8)) = false at c1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = false at c2
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 14 32 8) (env.load 14 32 8))
      (BitVec.ofNat 64 0) = true at c3
    rw [l0] at c2
    obtain ⟨gs, hd⟩ := tag_groups _ c2
    obtain ⟨e, hs64⟩ := hsz hd
    rw [l16, e, hult hs64, Bool.not_eq_false', decide_eq_true_eq] at c1
    rw [l32, zero_cond hl64, decide_eq_true_eq] at c3
    exact Eventually.monoR (n9_copy hpre hS hcpy hSm hX hA hm hpc hd (List.eq_nil_of_length_eq_zero c3) c1)
      fun _ h => .inr (.inl h)
  · -- runs: the probe
    have c1 := hc.1
    have c2 := hc.2.1
    change (!CmpOp.apply .eq .W64 (env.load 14 32 8) (BitVec.ofNat 64 1)) = true at c1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 14 32 8) (env.load 14 32 8))
      (BitVec.ofNat 64 0) = false at c2
    rw [l32, one_cond hl64, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    rw [l32, zero_cond hl64, decide_eq_false_iff_not] at c2
    exact .done _ (.inr (.inr (.inl (n9_probe hpre hS hX hA hm hpc (by omega)))))
  · -- one run: the last probe
    have c1 := hc.1
    change (!CmpOp.apply .eq .W64 (env.load 14 32 8) (BitVec.ofNat 64 1)) = false at c1
    rw [l32, one_cond hl64, Bool.not_eq_false', decide_eq_true_eq] at c1
    exact .done _ (.inr (.inr (.inr (n9_last hpre hS hX hA hm hpc c1))))

end
end

end ProverAsm.Bus.X64.VFold
