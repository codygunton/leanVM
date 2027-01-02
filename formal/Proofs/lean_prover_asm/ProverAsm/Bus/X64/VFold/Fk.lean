module

public import ProverAsm.Bus.X64.VFold.FkState
public meta import ProverAsm.Bus.X64.VFold.FkState
public import ProverAsm.Bus.X64.VFold.FkNet
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4

/-!
# `vertical::fold`'s task: the fold kernel

From `fz` (both input groups staged at 5632 and 7168, the challenge's words as ghosts 60 to 83) the
kernel's loop folds vector `c` of each group for `c = 0 … 3` and stores the even and odd lanes of
both at 1664 (`fold_pairs`). The walk (`wFz`, `sym_walk_shared`, its four passes unrolled) leaves the
192 words at 1664 as terms; the edge to `fk` makes them ghosts 200 to 391 (`σFk`), and `fkOk`
(`FkNet`) checks each against its source's fold (`fz_fold`). `fz_step`: at `fk`, the ghosts' group
is the two input groups folded (`Pfk`).
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverAsm.Bus.X64.ProductsInto.Kernel (lwk load_of_byteOf)
open ProverAsm.Field.Lanes (tab0 tab1)
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

sym_walk_shared wFz := run code jumpTargets cuts fz.i fz.S

/-- The edge from `fz` to `fk`: the walk's words at 1664, ghosts 200 to 391. Not compiled: the
walk's state is not. -/
noncomputable def σFk : List (Nat × Sym) :=
  (List.range' 200 192).map fun y => (y, ((findWrite 8 (1664 + 8 * (y - 200)) wFz.S0.mem).map (·.1)).getD (.lit 0))

end

public section

theorem fz_ok : edgeOkF 200 σFk fz fk 15 wFz.S0 dirtyB = true := by decide +kernel

theorem fz_cv : (fz.dirty ++ dirtyB).all (covered σFk [] fz fk) = true := by decide +kernel

/-! The fold's words, block by block. -/

theorem fz_fold0 : fkOkV σFk 0 = true := by decide +kernel
theorem fz_fold1 : fkOkV σFk 1 = true := by decide +kernel
theorem fz_fold2 : fkOkV σFk 2 = true := by decide +kernel
theorem fz_fold3 : fkOkV σFk 3 = true := by decide +kernel
theorem fz_fold4 : fkOkV σFk 4 = true := by decide +kernel
theorem fz_fold5 : fkOkV σFk 5 = true := by decide +kernel
theorem fz_fold6 : fkOkV σFk 6 = true := by decide +kernel
theorem fz_fold7 : fkOkV σFk 7 = true := by decide +kernel
theorem fz_fold8 : fkOkV σFk 8 = true := by decide +kernel
theorem fz_fold9 : fkOkV σFk 9 = true := by decide +kernel
theorem fz_fold10 : fkOkV σFk 10 = true := by decide +kernel
theorem fz_fold11 : fkOkV σFk 11 = true := by decide +kernel
theorem fz_fold12 : fkOkV σFk 12 = true := by decide +kernel
theorem fz_fold13 : fkOkV σFk 13 = true := by decide +kernel
theorem fz_fold14 : fkOkV σFk 14 = true := by decide +kernel
theorem fz_fold15 : fkOkV σFk 15 = true := by decide +kernel

/-- **The fold's words**: each its source's fold. -/
theorem fz_fold : fkOk σFk = true := by
  refine List.all_eq_true.mpr fun v hv => ?_
  have hv := List.mem_range.mp hv
  match v, hv with
  | 0, _ => exact fz_fold0
  | 1, _ => exact fz_fold1
  | 2, _ => exact fz_fold2
  | 3, _ => exact fz_fold3
  | 4, _ => exact fz_fold4
  | 5, _ => exact fz_fold5
  | 6, _ => exact fz_fold6
  | 7, _ => exact fz_fold7
  | 8, _ => exact fz_fold8
  | 9, _ => exact fz_fold9
  | 10, _ => exact fz_fold10
  | 11, _ => exact fz_fold11
  | 12, _ => exact fz_fold12
  | 13, _ => exact fz_fold13
  | 14, _ => exact fz_fold14
  | 15, _ => exact fz_fold15
  | _ + 16, h => omega

theorem σFk_none {j : Nat} (hj : j < 200) : σFk.lookup j = none := by
  unfold σFk
  exact lookup_range'_lt 192 200 j hj

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- **The fold kernel** (`fz` to `fk`): the folded group's words, the input groups folded; a kept
fact `X` carried. -/
theorem fz_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) fz (fun g d => Pfz S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr
      (AtCX k S inputs dst i m0 X fk (fun S inputs dst i m0 => Pfk S inputs r dst i m0)) st := by
  obtain ⟨hP, hx⟩ := hA.p
  obtain ⟨-, -, h21, -, -, -, -⟩ := stage_ctx hpre hS rfl rfl rfl hA hP.toPh
  obtain ⟨-, h6, h8, -⟩ := regions_base (k := k) (c := fz) rfl g st.data
  let env := fz.envAt k g st.data
  have hb8 : env.base 8 = g 23 := Env.base_eq h8
  have hb6 : env.base 6 = g 21 := Env.base_eq h6
  have hm0 : env.mem0 = st.data.dmem := rfl
  -- the environment's facts: the table, the challenge, the staged groups
  have htab : TblOk env := fun q hq => load_of_byteOf fun t ht => by
    have hj : 8 * q + t < (reduceNibbles ++ reduceNibbles).length := by simp [reduceNibbles]; omega
    rw [hm0, hb6, h21, const_now hpre hP.mem (t := (".LCPI400_1", reduceNibbles ++ reduceNibbles))
      (by simp [consts]) hj,
      (const_facts hpre (t := (".LCPI400_1", reduceNibbles ++ reduceNibbles)) (by simp [consts])).1 _ hj,
      ← List.getElem?_eq_getElem hj]
    exact tbl_bytes q hq t ht
  have hch : ChOk env r := chOk_of hpre rfl hP.ch
  obtain ⟨wa, hsa, hga⟩ := hP.st1
  obtain ⟨wb, hsb, hgb⟩ := hP.st2
  have grp : ∀ {o : Nat} {w : Fin 16 → Fin 3 → Fin 4 → BitVec 64}, StagedAt st.data.dmem (g 23) o w →
      GrpOk env o w := fun hs v m q => load_of_byteOf fun t ht => by
    rw [hm0, hb8, ← addr_add]
    exact hs v m q t ht
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wFz ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hkeep : ∀ j < 200, gOf σFk env j = g j := fun j hj => sv_keep (σFk_none hj)
  refine .done _ (to_loop hpre hS rfl rfl rfl hA hP.toPh (fun j hj => σFk_none (by omega)) (σFk_none (by decide))
    (fun j hj => σFk_none (by omega)) rfl rfl rfl (edgeOk2_of_edgeOkF fz_ok) fz_cv hm hpc hX hx fun hPh => ⟨hPh, ?_⟩)
  rw [hkeep 31 (by decide), vFold, ← hga, ← hgb]
  exact fkOk_group htab fz_fold hch (grp hsa) (grp hsb)

end

end

end ProverAsm.Bus.X64.VFold
