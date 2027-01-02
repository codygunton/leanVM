module

public import ProverAsm.Bus.X64.VFold.StageState
public meta import ProverAsm.Bus.X64.VFold.StageState
public import ProverAsm.Bus.X64.VFold.Search
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-!
# `vertical::fold`'s task: the first input group's search

`inputs[t].get(2 g)` (`Vertical.Input.get`) first asks whether the input's identity runs cover
the group, the search of `Search` over the input's runs at `32 g`: the probe `p2` (`p2_step`).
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

sym_walk wP2 := run code jumpTargets cuts p2.i p2.S

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- `p2`'s walk's leaf to the probe again. -/
theorem p2_again (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState} {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X)
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) p2 (fun g d => Pp2 S inputs dst i m0 g d ∧ X g d) g st)
    (hm : Match (p2.envAt k g st.data) wP2.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + p2.i))
    (hQ : Probe (tOnes inputs i) (ibuf m0 (task inputs i).1) (16 * (2 * (g 31).toNat))
      (gOf σP1 (p2.envAt k g st.data))) :
    AtCXlt k S inputs dst i m0 X p2 Pp2 (g 41).toNat st' := by
  have hP := hA.p.1
  obtain ⟨-, h21, h17, h5, h30, hM', hk⟩ := p2_ctx hpre hS (at2_fst hA)
  obtain ⟨hrs, hw, -, -⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  have hobj := (rng_obj hrs hw hQ.mid_lt).1
  rw [← hQ.run] at hobj
  exact ⟨_, hA.next (B := p2) (H' := Hv inputs dst i m0) (P' := fun G d => Pp2 S inputs dst i m0 G d ∧ X G d)
    hm hpc (σ := σP1) (p := 15) (lim := dirtyB) (by decide +kernel)
    (fresh_one hpre hS rfl rfl (by decide +kernel) rfl (by decide) (by decide +kernel) (hk hm) hP.loc hP.ret
      h17 h5 rfl (by decide) hobj)
    (alias_one rfl rfl hP.ret rfl rfl)
    (bounds_loop hpre (c := p2) (k := k) (G := gOf σP1 (p2.envAt k g st.data)) (d := st'.data) rfl rfl
      hP.loc h21
      (by rw [Env.base_eq (show (p2.envAt k (gOf σP1 (p2.envAt k g st.data)) st'.data).regions[11]? =
        some (g 26, 192) from rfl)]; exact hP.chal) h30)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨{toPh := hP.toPh.keep (hM' hm (by decide +kernel)) ((hm.df).trans hP.df)
        (fun j hj => gOf_keep p2 σP1 (by interval_cases j <;> rfl)) rfl,
      toProbe := hQ, g47 := hP.g47, rc := hP.rc },
      x_next hpre hS rfl hA hP.loc hm (by decide +kernel) (by decide) hX hA.p.2⟩, probe_drop hP.toProbe⟩

/-- `p2`'s walk's leaf to the last probe. -/
theorem p2_last (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState} {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X)
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) p2 (fun g d => Pp2 S inputs dst i m0 g d ∧ X g d) g st)
    (hm : Match (p2.envAt k g st.data) wP2.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + f2.i))
    (hQ : Last (tOnes inputs i) (ibuf m0 (task inputs i).1) (16 * (2 * (g 31).toNat))
      (gOf σP2 (p2.envAt k g st.data))) :
    AtCX k S inputs dst i m0 X f2 Pf2 st' := by
  have hP := hA.p.1
  obtain ⟨-, h21, h17, h5, h30, hM', hk⟩ := p2_ctx hpre hS (at2_fst hA)
  obtain ⟨hrs, hw, -, -⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  have hobj := (rng_obj hrs hw hQ.lt).1
  rw [← hQ.run] at hobj
  exact ⟨_, hA.next (B := f2) (H' := Hv inputs dst i m0) (P' := fun G d => Pf2 S inputs dst i m0 G d ∧ X G d)
    hm hpc (σ := σP2) (p := 15) (lim := dirtyB) (by decide +kernel)
    (fresh_one hpre hS rfl rfl (by decide +kernel) rfl (by decide) (by decide +kernel) (hk hm) hP.loc hP.ret
      h17 h5 rfl (by decide) hobj)
    (alias_one rfl rfl hP.ret rfl rfl)
    (bounds_loop hpre (c := f2) (k := k) (G := gOf σP2 (p2.envAt k g st.data)) (d := st'.data) rfl rfl
      hP.loc h21
      (by rw [Env.base_eq (show (f2.envAt k (gOf σP2 (p2.envAt k g st.data)) st'.data).regions[11]? =
        some (g 26, 192) from rfl)]; exact hP.chal) h30)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨{toPh := hP.toPh.keep (hM' hm (by decide +kernel)) ((hm.df).trans hP.df)
        (fun j hj => gOf_keep p2 σP2 (by interval_cases j <;> rfl)) rfl,
      toLast := hQ, g47 := hP.g47, rc := hP.rc },
      x_next hpre hS rfl hA hP.loc hm (by decide +kernel) (by decide) hX hA.p.2⟩⟩

/-- **The first input group's probe**: the search halves its range, to the probe again or, one run
left, to the last probe. -/
theorem p2_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) p2 (fun g d => Pp2 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCXlt k S inputs dst i m0 X p2 Pp2 (g 41).toNat st ∨
      AtCX k S inputs dst i m0 X f2 Pf2 st) st := by
  obtain ⟨hagain, hlast⟩ := p2_search hpre hS (at2_fst hA)
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wP2 ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => .done _ (.inl (p2_again hpre hS hX hA hm hpc (hagain hc.1))),
      fun st' ⟨hm, hc, hpc⟩ => .done _ (.inr (p2_last hpre hS hX hA hm hpc (hlast hc.1))), trivial⟩

end

end

end ProverAsm.Bus.X64.VFold
