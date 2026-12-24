module

public import ProverAsm.Bus.X64.Products.RET.Drop

/-!
# `gkr::prove_products_with`: `RET`'s run, from `res` to the return

`ret_run`: from `res` with `PRes`, the walks `res → dg → f1 → f2 → f3` and the return give
`ProductsPost`: the drop of the layers (`res_dg`), each clone freed or skipped (`clone_free`,
`clone_skip`), the return (`ret_exit`). No leaf of these walks reaches a panic site.
-/

namespace ProverAsm.Bus.X64.Products.R

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)
open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Compile LeanVM.Protocol.Verifier

set_option Elab.async false

public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

theorem dg_task (g : Nat → BitVec 64) : (RET.dg.regions g)[24]? = some (g taskG, 1) := by unfold RET.dg; exact cut3_task g
theorem f1_task (g : Nat → BitVec 64) : (RET.f1.regions g)[24]? = some (g taskG, 1) := by unfold RET.f1; exact cut3_task g
theorem f2_task (g : Nat → BitVec 64) : (RET.f2.regions g)[24]? = some (g taskG, 1) := by unfold RET.f2; exact cut3_task g
theorem f3_task (g : Nat → BitVec 64) : (RET.f3.regions g)[24]? = some (g taskG, 1) := by unfold RET.f3; exact cut3_task g

/-- **A clone's cut** (`dg`, `f1`, `f2`, from `PRet t`): its walk's two leaves, the skip for an empty
`ones` (`clone_skip`) and the `free` (`clone_free`), reach the next cut with `PRet (t + 1)`. -/
theorem clone_walk (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr) {A B : Cut2} (hAs : Std A)
    (hBs : Std B) (hAt : ∀ g, (A.regions g)[24]? = some (g taskG, 1))
    (hBt : ∀ g, (B.regions g)[24]? = some (g taskG, 1)) (hAd : A.dirty.tail = [(24, 0, 1)])
    (hBd : (24, 0, 1) ∈ B.dirty) (hAl : A.rs.length = 25) (hAb : A.born = [8, 9]) (hBa : B.aliases.tail = [])
    (hBb : B.bounds.drop 17 = []) (hBl : B.rs.length = 25) {t : Fin 3} {S0 S1 : SState}
    (hw : run code jumpTargets RET.stops A.i A.S = some
      [⟨[(SBool.cmp .eq .W64 (.var (420 + t.val)) (.lit 0), true)], S0, .at B.i⟩,
       ⟨[(SBool.cmp .eq .W64 (.var (420 + t.val)) (.lit 0), false)], S1, .call "free" B.i⟩])
    (hret : BL.retsOk A (run code jumpTargets RET.stops A.i A.S) = true)
    (hw0 : writesWithin S0 R.stk = true) (hw1 : writesWithin S1 R.stk = true)
    (hrsp : S1.reg .rsp = some (.ptr 8 (-8))) (hrdi : S1.reg .rdi = some (.var (E.blkG t)))
    (hok0 : edgeOk2 [] A B 25 S0 RET.lims = true) (hok1 : callOk2 [] [] [] A B 25 S1 RET.lims [] [] = true)
    {s : GkrState} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PRet rt S σ0 m0 T pool wp cell dtpoff sc a s sp bytes t.val g d) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) B
      (fun g d => Base m0 g d ∧ PRet rt S σ0 m0 T pool wp cell dtpoff sc a s sp bytes (t.val + 1) g d) g' st') st := by
  rw [hw] at hret
  refine hA.walk hp hw (BL.retsOk_retOk hret)
    ⟨fun st' ⟨hm, _, hpc⟩ => .done _ ⟨_, clone_skip hpre hS hAs hBs hAt hBt hAd hBd hAl hBa hBb hBl hA hm hpc hw0 hok0⟩,
     fun st' ⟨hm, hc, hpc⟩ => (clone_free hpre hS hSr hfree hAs hBs hAt hBt hAd hBd hAl hAb hBa hBb hBl hA hm hpc hw1
       hrsp hrdi hok1 hc.1).mono fun _ h => ⟨_, h⟩, trivial⟩

/-- **`RET`'s run**: from `res` with `PRes` (the walk done at `s`), the return with `ProductsPost`. -/
theorem ret_run (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {Sr : Nat} (hSr : Sr + 3200 ≤ S) (hfree : FreeSpec rt Sr)
    (hdrop : DropVecsSpec dropLayerVecsLabel layerVecsHdrs rt Sr)
    {s : GkrState} {sp : Sponge} {bytes : List UInt8} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) res
      (fun g d => Base m0 g d ∧ PRes rt S σ0 m0 T pool wp cell dtpoff sc a s sp bytes g d) g st) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      ProductsPost rt S σ0 T pool wp sc a m0 st'.data) st := by
  obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ := RET.rets
  rw [RET.wkRes] at hr0
  refine hA.walk hp RET.wkRes (BL.retsOk_retOk hr0) ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  refine (res_dg hpre hS hSr hdrop hA hm hpc).bind fun st2 hA2 => ?_
  obtain ⟨hw0, hw1, hrsp1, hrdi1, hw2, hw3, hrsp2, hrdi2, hw4, hw5, hrsp3, hrdi3, hw6⟩ := RET.freeLeaves
  refine (clone_walk (t := 0) hp hpre hS hSr hfree cut2_std cut2_std dg_task f1_task rfl (by decide) rfl rfl rfl rfl
    rfl RET.wkDg hr1 hw0 hw1 hrsp1 hrdi1 RET.okDgF1 RET.callDgF1 hA2).bind fun st3 ⟨_, hA3⟩ => ?_
  refine (clone_walk (t := 1) hp hpre hS hSr hfree cut2_std cut2_std f1_task f2_task rfl (by decide) rfl rfl rfl rfl
    rfl RET.wkF1 hr2 hw2 hw3 hrsp2 hrdi2 RET.okF1F2 RET.callF1F2 hA3).bind fun st4 ⟨_, hA4⟩ => ?_
  refine (clone_walk (t := 2) hp hpre hS hSr hfree cut2_std cut2_std f2_task f3_task rfl (by decide) rfl rfl rfl rfl
    rfl RET.wkF2 hr3 hw4 hw5 hrsp3 hrdi3 RET.okF2F3 RET.callF2F3 hA4).bind fun st5 ⟨_, hA5⟩ => ?_
  rw [RET.wkF3] at hr4
  exact hA5.walk hp RET.wkF3 (BL.retsOk_retOk hr4) ⟨fun st6 ⟨hm, _, hpc⟩ => .done _ (ret_exit hpre hS hA5 hm hpc), trivial⟩

end

end

end ProverAsm.Bus.X64.Products.R
