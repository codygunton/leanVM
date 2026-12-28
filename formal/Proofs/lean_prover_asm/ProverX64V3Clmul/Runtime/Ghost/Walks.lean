module

public import ProverX64V3Clmul.Runtime.Ghost.Cfg
import Elf.X64.Sym.AccFrame
import ProverAsm.Heavy

/-!
# The part of `RunCfg.Ok` that a function without library calls takes (x86-64)

`RunCfg.Walks`: a run of instructions in the bytes `Rd` and `Wr` is a run under `E`, whose stack is among them. `E.Ok` gives it (`RunCfg.Ok.walks`), and the
program's own run has it with no contract of the runtime (`seq_walks`): one proof then gives a function's sequential contract and its contract in a claim.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym

public section

/-- **The run `E` takes confined walks**, and its stack is its own. -/
structure RunCfg.Walks [Host] (E : RunCfg) : Prop where
  run : ∀ s P, Eventually (step1Acc (E.Rd s.data.dmem) (E.Wr s.data.dmem) Host.exe) P s → Eventually E.tr P s
  stk : ∀ d q, E.Stk q → E.Rd d q ∧ E.Wr d q

variable [Host] {E : RunCfg}

theorem RunCfg.Ok.walks (h : E.Ok) : E.Walks := ⟨h.run, h.stk⟩

/-- The program's own run, which may stop at any stop entry. -/
theorem seqStop_walks (rt : Runtime) : (seqStopCfg rt).Walks := ⟨fun _ _ h ↦ h.step1, fun _ _ _ ↦ ⟨trivial, trivial⟩⟩

/-- The program's own run. -/
theorem seq_walks (rt : Runtime) : (seqCfg rt).Walks := ⟨fun _ _ h ↦ h.step1, fun _ _ _ ↦ ⟨trivial, trivial⟩⟩

/-- **A walk under the run `E`** (`walkE`). -/
theorem RunCfg.Walks.walk (hE : E.Walks) {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} {env : Env}
    (hp : NativeRustcX64.Placed code k) {i : Nat} {S : SState} {lv : List Leaf} (hw : NativeRustcX64.Sym.run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk env k) lv) {st : MachineState}
    (hRd : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → ∀ i < n, E.Rd st.data.dmem (b + BitVec.ofNat 64 i))
    (hWr : ∀ (r : Nat) (b : BitVec 64) (n : Nat), env.regions[r]? = some (b, n) → r ∉ env.roRegions → ∀ i < n,
      E.Wr st.data.dmem (b + BitVec.ofNat 64 i))
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds env k st' → Eventually E.tr R st') lv) : Eventually E.tr R st := by
  obtain ⟨d, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.bindR (hE.run ⟨d, _⟩ _ (run_reachesAcc hp hw hwf (fun _ h ↦ mem_of_allOf hret h) hm hRd hWr))
    fun st ⟨lf, hlf, h⟩ ↦ mem_of_allOf cont hlf st h

end

end ProverAsm.Runtime
