module

public import ProverAsm.Whir.Rec.OpenFirst.PathWalks
public import ProverAsm.Whir.Rec.OpenFirst.Mid8
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics
import Elf.X64.Sym.Sound
import ProverAsm.Heavy

/-!
# The openings of level 0: `tzcnt` with its zero flag (x86-64)

`step_tz`: the `tzcnt` at directive 3978, which the branch at 3985 reads: it sets the zero flag where the count is zero. The symbolic executor leaves this flag unknown.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Whir.Rec.Kit
open Kraken.X64 (Operation)

public section

theorem code3978 : ProverX64V3Clmul.Whir.WhirRecursiveProverWithPreparedBasis.code[3978]? = some (.instr (.regular .W64 .W64 (.tzcnt (.low .rax .W64) tzSrc))) := by decide +kernel

variable [Host] {env : Env} {S : SState} {m : MachineData}

/-- **`tzcntq 520(%rsp), %rax`**, with the zero flag. -/
theorem step_tz {k : Nat} (hk : [.instr (.regular .W64 .W64 (.tzcnt (.low .rax .W64) tzSrc))].IsInfixAt Host.prog k) (hwf : env.WFRo) (hm : Match env S m) {v : NativeRustcX64.Sym} (hv : S.readRM tzSrc = some v) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 1) ∧ Match env (afterTz v S) st.data) ⟨m, Host.addrOf k⟩ := by
  refine Eventually.step1 (Host.eventually_of_interpE (env := env) hk ?_)
  simp only [Directive.interp, Instr.interp, Operation.interp]
  refine hm.readRM hwf hv _ ?_
  intro st
  have hc : (NativeRustcX64.Sym.un .ctz .W64 v).eval env = ext .W64 (low .W64 (v.eval env)).ctz := rfl
  have h0 : ∀ y : BitVec Width.W64.bits, (low .W64 (ext .W64 y) == low .W64 (Sym.eval env (.lit 0))) = (y == 0) := fun y ↦ by
    simp only [low_W64, ext_W64, Sym.eval]; rfl
  generalize (low .W64 (v.eval env)).ctz = y at hc ⊢
  generalize (low .W64 (v.eval env) == 0) = cf
  have hS : (S.setFlags ⟨none, some (.cmp .eq .W64 (.un .ctz .W64 v) (.lit 0)), none, none⟩).setR (.low .rax .W64) (.un .ctz .W64 v) = some (afterTz v S) := rfl
  refine ⟨rfl, (hm.setFlags (st := ⟨cf, st.pf, st.af, y == 0, st.sf, st.of⟩) _ ?_).setR hS hc⟩
  refine ⟨(fun _ h ↦ nomatch h), fun b h ↦ ?_, (fun _ h ↦ nomatch h), (fun _ h ↦ nomatch h)⟩
  cases h
  simp only [SBool.eval, CmpOp.apply, hc]
  exact (h0 y).symm

end

end ProverAsm.Whir.Rec.OpenFirst
