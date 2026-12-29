module

public import Elf.X64.Sym.Run
public import Elf.X64.Sym.Walk
import ProverAsm.Heavy

/-!
# The direction flag along the prover's own code

A symbolic state of the prover's code describes the direction flag (`Match.df`): it is the environment's. So a run
between two states of one environment keeps the flag, and no premise on the host's other code (`DfKept`) is necessary.

- `df_of_match`: two machine states of one environment have the same flag.
- `block_then`: a block's run, the flag kept for what follows.
- `walk_leaves`: a walk's leaves, the flag kept.
-/

namespace ProverX64V3Clmul.Runtime

open NativeRustcX64 NativeRustcX64.Sym

public section

/-- **Two machine states of one environment have the same direction flag.** -/
theorem df_of_match [Kraken.Labels] {env : Env} {S S' : SState} {m m' : MachineData} (h : Match env S m)
    (h' : Match env S' m') : m'.df = m.df := h'.df.trans h.df.symm

variable [Host] {env : Env}

/-- **The direction flag along a block's run**: from a state that `S` describes to one that `S'` describes in the same
environment, the continuation may assume the flag as at the run's start. -/
theorem block_then {S S' : SState} {P R : MachineState → Prop} {s : MachineState} (hm : Match env S s.data)
    (h : Eventually (step1 Host.exe) (fun st ↦ Match env S' st.data ∧ P st) s)
    (cont : ∀ st, Match env S' st.data ∧ P st → st.data.df = s.data.df → Eventually (step1 Host.exe) R st) :
    Eventually (step1 Host.exe) R s :=
  Eventually.bind h fun st hq ↦ cont st hq (df_of_match hm hq.1)

/-- **A walk's leaves**, with the direction flag kept. -/
theorem walk_leaves {k : Nat} {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} (hp : Placed code k)
    {i : Nat} {S : SState} {lv : List Leaf} (hw : run code jt cuts i S = some lv) (hwf : env.WFRo)
    (hret : ∀ lf ∈ lv, lf.stop.RetOk env k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + i))
    (hm : Match env S st.data) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ lf ∈ lv, lf.Holds env k st' ∧ st'.data.df = st.data.df) st :=
  walk_cases hp hw hwf hret hpc hm fun lf hlf _ h ↦ .done _ ⟨lf, hlf, h, df_of_match hm h.1⟩

end

end ProverX64V3Clmul.Runtime

#guard_axioms ProverX64V3Clmul.Runtime.block_then
#guard_axioms ProverX64V3Clmul.Runtime.walk_leaves
