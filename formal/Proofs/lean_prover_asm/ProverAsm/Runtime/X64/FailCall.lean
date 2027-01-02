module

public import Elf.X64.Sym.Cfg.Rt
public import ProverAsm.Runtime.X64.FailStop
import ProverAsm.Heavy

/-!
# The call of `handle_error` after a failed allocation, its accesses confined

`fail_callAcc` is `stop_callAcc` for a piece of code that puts the layout's alignment in RDI and calls `raw_vec::handle_error`: the stop is a
failed allocation (`FailStop`), not a capacity overflow.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

public section

variable [Host]

/-- **A piece of code that calls `handle_error` with a layout's alignment** `c` in RDI, run from directive `d` with 8 bytes of stack. -/
theorem fail_callAcc {Rd Wr : BitVec 64 → Prop} {code : List Directive} {jt : List (Nat × Nat)} {k : Nat} (hp : NativeRustcX64.Placed code k) {d d' c : Nat}
    {lv : List Leaf} (hw : run code jt [] d stopS = some lv)
    (hl : ∀ lf ∈ lv, lf.stop = .call rawVecHandleErrorLabel d' ∧ lf.S.reg .rdi = some (.lit c)) (hc : BitVec.ofNat 64 c ≠ 0) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + d)) (h8 : 8 ≤ (rspOf st.data).toNat) (hmap : Mapped st.data.dmem (rspOf st.data - 8#64) 8)
    (hRd : ∀ i < 8, Rd (rspOf st.data - 8#64 + BitVec.ofNat 64 i)) (hWr : ∀ i < 8, Wr (rspOf st.data - 8#64 + BitVec.ofNat 64 i))
    (href : Host.refuses) : Eventually (step1Acc Rd Wr Host.exe) FailStop st := by
  have hnw : NoWrap (rspOf st.data - 8#64) 8 := by
    unfold NoWrap
    have := (rspOf st.data).isLt
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
    simp
    omega
  let env : Env := Env.ofMachine st.data [(rspOf st.data - 8#64, 8)] (fun _ ↦ 0) (Host.addrOf (k + d')).toBitVec
  have hall : AllOf (fun e : BitVec 64 × Nat ↦ Mapped env.mem0 e.1 e.2 ∧ NoWrap e.1 e.2) env.regions := ⟨⟨hmap, hnw⟩, trivial⟩
  have hwf : env.WFRo := (Env.wf_of hall (List.pairwise_singleton _ _)).toWFRo
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), [(rspOf st.data - 8#64, 8)][r]? = some (b, n) → b = rspOf st.data - 8#64 ∧ n = 8 := by
    intro r b n hr
    match r, hr with
    | 0, hr =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
      exact ⟨hr.1.symm, hr.2.symm⟩
  refine walk_casesAcc hp hw hwf (fun lf hlf ↦ ?_) (fun r b n hr i hi ↦ by obtain ⟨rfl, rfl⟩ := hreg r b n hr; exact hRd i hi)
    (fun r b n hr _ i hi ↦ by obtain ⟨rfl, rfl⟩ := hreg r b n hr; exact hWr i hi) hpc ?_ fun lf hlf st' hh ↦ ?_
  · rw [(hl lf hlf).1]
    rfl
  · refine match_ofMachine (hregions := ⟨rfl, trivial⟩) ⟨?_, trivial⟩ trivial trivial trivial
    show rspOf st.data = (rspOf st.data - 8#64) + BitVec.ofInt 64 8
    rw [show BitVec.ofInt 64 8 = 8#64 from rfl, BitVec.sub_add_cancel]
  · have hok := hh.2.2
    rw [(hl lf hlf).1] at hok
    refine .done _ ⟨hok.1, ?_, href⟩
    rw [show reg st'.data .rdi = _ from hh.1.regs .rdi _ (hl lf hlf).2]
    exact hc

end

end ProverAsm.Runtime

#guard_axioms ProverAsm.Runtime.fail_callAcc
