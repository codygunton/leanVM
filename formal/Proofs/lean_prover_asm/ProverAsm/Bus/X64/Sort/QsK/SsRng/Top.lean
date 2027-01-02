module

public import ProverAsm.Bus.X64.Sort.QsK.SsRng.Step
public import ProverAsm.Bus.X64.Sort.QsK.Quick
public import ProverAsm.Bus.X64.Sort.QsK.Range

/-!
# `quicksort<Range<usize>>`'s small sort: the frame's top to its return

`cut_step`: from each cut of the table (`node`, `fact`), the return or a cut of smaller measure (`μ`). `top_done`:
from any of them, the small sort returns (`Cfg.spec2`). `ss_done`: from `ss`, the small sort returns, the step
`QsK.SsStep` asks of the monomorph.
-/

namespace ProverAsm.Bus.X64.Sort.QsK.SsRng

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort
open ProverAsm.Bus.X64.Sort.Qs
open ProverX64V3Clmul.Bus.Closure10Closure2Closure05

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S L : Nat} {σ : RtState} {xs : List T} {m0 : MachineData}

/-- **Each cut's step.** -/
theorem cut_step (hp : Placed code k) (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S) (n : Nat)
    (g : Nat → BitVec 64) (st : MachineState) (hA : AtQ 16 F' k S σ xs m0 (node n) (fact rt S σ xs m0 n) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 n g st.data) st := by
  match n, hA with
  | 0, hA => exact s8_step hp hpre hS hA
  | 1, hA => exact q1_step hp hpre hS hA
  | 2, hA => exact q2_step hp hpre hS hA
  | 3, hA => exact s2_step hp hpre hS hA
  | 4, hA => exact lp_step hp hpre hS hA
  | 5, hA => exact la_step hp hpre hS hA
  | 6, hA => exact lb_step hp hpre hS hA
  | 7, hA => exact lz_step hp hpre hS hA
  | 8, hA => exact rp_step hp hpre hS hA
  | 9, hA => exact ra_step hp hpre hS hA
  | 10, hA => exact rb_step hp hpre hS hA
  | 11, hA => exact rz_step hp hpre hS hA
  | 12, hA => exact mg_step hp hpre hS hA
  | n + 13, hA => exact od_step hp hpre hS hA

/-- **From the frame's top, the small sort returns**: from any cut of the table, `cur` sorted after `pre`. -/
theorem top_done (hp : Placed code k) (hpre : Pre LeR rt S L σ xs m0) (hS : 848 ≤ S) {j : Nat}
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtQ 16 F' k S σ xs m0 (node j) (fact rt S σ xs m0 j) g st) :
    Eventually (step1 Host.exe) (DonePS NoStop PairAt 16 LeR rt S σ xs m0) st :=
  Cfg.spec2 node (fun _ => H 16 xs m0) (fact rt S σ xs m0) μ (fun n g st hA => cut_step hp hpre hS n g st hA) hA

/-- **From `ss`, the small sort returns**, with `40` bytes of stack for `sort8_stable` past the frame. -/
theorem ss_done (hs8 : S8 rt) (hp : Placed code k) : QsK.SsStep QsK.Range.C rt k (40 + rng.F) :=
  fun S L σ xs m0 g st hS hpre hA =>
    (ss_step hs8 hp hpre hS hA).bind fun _ h => h.elim (.done _) fun ⟨_, _, hA'⟩ =>
      top_done hp hpre (le_trans (by decide) hS) hA'

end

end

end ProverAsm.Bus.X64.Sort.QsK.SsRng
