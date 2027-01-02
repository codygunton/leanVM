module

public import ProverX64V3Clmul.Whir.LigeroOpen.LevelCuts
import all ProverX64V3Clmul.Whir.LigeroOpen.LevelCuts
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics
import Elf.X64.Sym.Sound
import ProverAsm.Heavy

/-!
# `LigeroWitness::open`: `tzcnt` with its zero flag

`step_tz`: the `tzcnt` at directive 643, whose zero flag the branch at 651 reads: it is set where the count is zero. The symbolic executor leaves it unknown.
-/

namespace ProverX64V3Clmul.Whir.LigeroOpen

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open Kraken.X64 (Operation)

public section

theorem code643 : ProverX64V3Clmul.Whir.LigeroWitnessOpen.code[643]? = some (.instr (.regular .W64 .W64 (.tzcnt (.low .rax .W64) tzS))) := by decide +kernel

theorem read643 : c643.S.readRM tzS = some (.var 43) := by decide +kernel

variable [Host] {env : Env} {S : SState} {m : MachineData}

/-- **`tzcntq 144(%rsp), %rax`**, with the zero flag. -/
theorem step_tz {k : Nat} (hk : [.instr (.regular .W64 .W64 (.tzcnt (.low .rax .W64) tzS))].IsInfixAt Host.prog k) (hwf : env.WFRo) (hm : Match env S m) {v : Sym} (hv : S.readRM tzS = some v) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ Match env (aftTz v S) st.data) ⟨m, Host.addrOf k⟩ := by
  refine Eventually.step1 (Host.eventually_of_interpE (env := env) hk ?_)
  simp only [Directive.interp, Instr.interp, Operation.interp]
  refine hm.readRM hwf hv _ ?_
  intro st
  have hc : (Sym.un .ctz .W64 v).eval env = ext .W64 (low .W64 (v.eval env)).ctz := rfl
  have h0 : ∀ y : BitVec Width.W64.bits, (low .W64 (ext .W64 y) == low .W64 (Sym.eval env (.lit 0))) = (y == 0) := fun y ↦ by
    simp only [low_W64, ext_W64, Sym.eval]; rfl
  generalize (low .W64 (v.eval env)).ctz = y at hc ⊢
  generalize (low .W64 (v.eval env) == 0) = cf
  have hS : (S.setFlags ⟨none, some (.cmp .eq .W64 (.un .ctz .W64 v) (.lit 0)), none, none⟩).setR (.low .rax .W64) (.un .ctz .W64 v) = some (aftTz v S) := rfl
  refine ⟨rfl, (hm.setFlags (st := ⟨cf, st.pf, st.af, y == 0, st.sf, st.of⟩) _ ?_).setR hS hc⟩
  refine ⟨(fun _ h ↦ nomatch h), fun b h ↦ ?_, (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩
  cases h
  simp only [SBool.eval, CmpOp.apply, hc]
  exact (h0 y).symm

end

end ProverX64V3Clmul.Whir.LigeroOpen
