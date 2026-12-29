module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Enter
public import ProverX64V3Clmul.Execute.ExecOnce.Disp
public import ProverX64V3Clmul.Execute.ExecOnce.DispHead
public import ProverAsm.Heavy

/-!
# Part of `InlWalk` (x86-64)

Declarations of `ProverX64V3Clmul.Execute.ExecOnce.PlanJob.InlWalk`:
`clearOk`, `dClear`, `ok_dClear`, `clear_walk`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten eval_load)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK eoI lvOf)

@[expose] public section

/-- **The clear's leaves**: `IN_TASK`'s byte `0`, nothing else written, RBX, RBP and R13 kept. -/
def clearOk (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ decide (lf.stop = .at 381) && decide (lf.S.reg .rsp = some (.ptr 0 16)) && wroteAt 1 0 1 (.lit 0)
      lf.S.mem && writesIn [1] lf.S &&
    keepsAll lf.S [.rbx, .rbp, .r13]

set_option Elab.async false in
sym_walk dClear := run code jt (Disp.dCuts [378, 381]) 378 (clrS eoK [])

end

public section

theorem ok_dClear : clearOk (lvOf (run code jt (Disp.dCuts [378, 381]) 378 (clrS eoK []))) = true := by
  rw [dClear]; decide +kernel

variable [Host] {k n : Nat} {B it : BitVec 64} {st : MachineState}

/-- **The clear of `IN_TASK`.** -/
theorem clear_walk (hp : Placed code k) (hnw : NoWrap B 2912) (hmap : Mapped st.data.dmem B 2912)
    (hpc : st.pc = Host.addrOf (k + 378))
    (hrsp : rspOf st.data = B + 16#64) (hit : (st.data.dmem.get? it).isSome) (hoff : ¬ InRange B 2912 it)
    (hw : WordAt st.data.dmem (B + BitVec.ofNat 64 24) 8 it.toNat) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 381) ∧ rspOf st'.data = B + 16#64 ∧
        st'.data.df = st.data.df ∧
      (∀ x ∈ ([.rbx, .rbp, .r13] : List Reg64), reg st'.data x = reg st.data x) ∧ st'.data.dmem.get? it = some 0 ∧
      ∀ q, q ≠ it → st'.data.dmem.get? q = st.data.dmem.get? q) st := by
  let env : Env := { Env.ofMachine st.data [(B, 2912), (it, 1)] with roRegions := [] }
  have h01 : Apart B 2912 it 1 := ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero] at hin
    exact hoff hin
  have hwf : env.WFRo :=
    (Env.wf_of (env := env) ⟨⟨hmap, hnw⟩, ⟨fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        rw [BitVec.add_zero]
        exact hit, by unfold NoWrap; have := it.isLt; omega⟩,
      trivial⟩ (List.pairwise_pair.mpr h01)).toWFRo
  have hb0 : env.regions[0]? = some (B, 2912) := rfl
  have hb1 : env.regions[1]? = some (it, 1) := rfl
  have hLit : env.load 0 24 8 = it := by
    rw [eval_load (v := it.toNat) hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hm0 : Match env (clrS eoK []) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = B + BitVec.ofInt 64 16
      exact hrsp
    · show env.load 0 24 8 = it + BitVec.ofInt 64 0
      rw [hLit]
      exact (BitVec.add_zero _).symm
  refine walk_cases hp (lv := lvOf (run code jt (Disp.dCuts [378, 381]) 378 (clrS eoK [])))
      (dClear.trans (by rw [dClear]; rfl)) hwf (fun lf hlf ↦ ?_) hpc hm0
    fun lf hlf st' h' ↦ ?_
  · have := List.all_eq_true.mp ok_dClear lf hlf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1]
    trivial
  obtain ⟨hm', -, hpc'⟩ := h'
  have hl := List.all_eq_true.mp ok_dClear lf hlf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨hst, hsp⟩, hz⟩, hwi⟩, hkeep⟩ := hl
  rw [hst] at hpc'
  refine .done _ ⟨hpc', (hm'.regs .rsp _ hsp).trans (by show B + BitVec.ofInt 64 16 = B + 16#64; rfl), hm'.df,
    fun x hx ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hx, ?_, fun q hq ↦ get?_of_unwritten hm' hwf hwi fun r
        hr b sz hb hin ↦ ?_⟩
  · have := hm'.bytesAt_write hb1 (o := 0) (n := 1) (by decide) (wroteAt_get hz) 0 (by simp)
    simp only [BitVec.add_zero] at this
    rw [this, List.getElem_map, List.getElem_range]
    show some (Sym.byteOf (BitVec.ofNat 64 0) 0) = some 0
    decide
  · rw [List.mem_singleton] at hr
    subst hr
    rw [hb1] at hb
    cases hb
    exact hq (ProverX64V3Clmul.Runtime.eq_of_inRange_one hin)

end

#guard_axioms clear_walk

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
