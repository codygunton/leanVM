module

public import ProverAsm.Runtime.RegsIn
public import Elf.X64.Sym.Cfg.Acc
public import ProverAsm.Runtime.X64.CallR
public import ProverAsm.Runtime.X64.CallRule

/-!
# Runs of `fold_group` under any step relation that takes confined steps

`fold_group::<N>`'s proof runs under a step relation `tr` that takes every step reading only bytes of `Rd` and writing
only bytes of `Wr` (`Lift`): the plain step (`Lift.plain`), or a pool claim's confined one. `exec_atR` and `walk_dfR` run a
block and a walk so, their environments' regions within `Rd` and `Wr` (`EnvIn`); `MemsetR` is what the proof takes of
`memset`.
-/

namespace ProverX64V3Clmul.KeccakGkr.FoldGroup

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime

@[expose] public section

/-- `tr` takes every step that reads only `Rd` and writes only `Wr`. -/
abbrev Lift [Host] (tr : MachineState → (MachineState → Prop) → Prop) (Rd Wr : BitVec 64 → Prop) : Prop :=
  ∀ s P, step1Acc Rd Wr Host.exe s P → Eventually tr P s

/-- **`memset`'s contract under `tr`**, with `S` bytes of stack: called with its stack within `Rd` and `Wr` and its
destination within `Wr`. -/
def MemsetR [Host] (tr : MachineState → (MachineState → Prop) → Prop) (Rd Wr : BitVec 64 → Prop) (S : Nat) : Prop :=
  SpecR tr (Kraken.label! "memset") (fun m ↦ (MemsetPre m ∧ StackOk m S ∧ CallRule m) ∧
      (∀ q, scratchRet m S q → Rd q ∧ Wr q) ∧ ∀ q, InRange (reg m .rdi) (reg m .rdx).toNat q → Wr q)
    (fun m m' ↦ UpToScratch S MemsetPost m m' ∧ m'.df = false)

end

public section
variable [Host] {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}

omit [Host] in
/-- The plain step takes every confined one. -/
theorem Lift.plain [Host] : Lift (step1 Host.exe) Rd Wr := fun _ _ h ↦ h.step1

/-- The machine's steps that keep the library's fixed bytes take every confined step that writes none of them. -/
theorem Lift.fix {rt : Runtime} (hw : ∀ q, Wr q → ∀ b, ¬ rt.Fixes q b) : Lift (ProverAsm.Runtime.X64.Conf.fix rt).tr Rd Wr := fun s P h ↦
  (ProverAsm.Runtime.X64.Conf.fix rt).lift s P (h.mono (fun _ _ ↦ trivial) hw)

theorem MemsetR.of_spec {rt : Runtime} {S : Nat} (h : MemsetSpec rt S) (hw : ∀ q, Wr q → ∀ b, ¬ rt.Fixes q b) :
    MemsetR (ProverAsm.Runtime.X64.Conf.fix rt).tr Rd Wr S := fun m hm ↦
  h.toCallR m ⟨hm.1.1, hm.1.2.1, hm.1.2.2, fun _ _ ↦ trivial, fun q hq ↦ hw q (hq.elim (hm.2.2 q) fun h ↦ (hm.2.1 q h).2)⟩

/-- **A block** (`exec_at_ro`) under `tr`. -/
theorem exec_atR {env : Env} {ds : List Directive} {k : Nat} {S S' : SState} {x : Exit} {st : MachineState}
    {R : MachineState → Prop} (hl : Lift tr Rd Wr) (hk : ds.IsInfixAt Host.prog k) (hx : exec ds S = some (S', x))
    (hwf : env.WFRo) (hin : EnvIn Rd Wr env) (hret : ∀ l, x = .call l → env.ret = (Host.addrOf (k + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf k) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env x (Host.addrOf (k + ds.length)) st' → Eventually tr R st') :
    Eventually tr R st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.thenR hl (exec_soundAcc hk hx hwf hret hm (fun r b n hr i hi ↦ (hin r b n hr i hi).1)
    fun r b n hr hn i hi ↦ (hin r b n hr i hi).2 hn) fun st' h ↦ cont st' h.1 h.2

/-- **A walk's leaves**, with the direction flag kept, under `tr`. -/
theorem walk_dfR {code : List Directive} {k : Nat} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k)
    (hl : Lift tr Rd Wr) {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv) {env : Env}
    (hwf : env.WFRo) (hin : EnvIn Rd Wr env) (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + i)) (hm : Match env S st.data) :
    Eventually tr (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st' ∧ st'.data.df = st.data.df) st := by
  obtain ⟨m, pc⟩ := st
  simp only at hpc
  subst hpc
  exact Eventually.thenR hl (run_reachesAcc hp hw hwf hret hm (fun r b n hr i hi ↦ (hin r b n hr i hi).1)
    fun r b n hr hn i hi ↦ (hin r b n hr i hi).2 hn) fun st' ⟨lf, hlf, h⟩ ↦
      .done _ ⟨lf, hlf, h, h.1.df.trans hm.df.symm⟩

end

end ProverX64V3Clmul.KeccakGkr.FoldGroup
