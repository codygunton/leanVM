module

public import ProverX64V3Clmul.Shim.ProgramNew.Enc.Check
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Enc.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# The encode loop's walks: the stores and the dispatch

From the stores (`st`) to `valid0`, the next instruction (`nx`) or a failed bounds check, and from
`nx` through `.LJTI188_0`; their leaves' checks.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Enc

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew (code jumpTargets)
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wSt := run code jumpTargets encCuts st.i st.S

sym_walk wNx := run code jumpTargets encCuts nx.i nx.S

/-- **The stores' leaves.** -/
theorem st_ok : ∃ lv, run code jumpTargets encCuts st.i st.S = some lv ∧ lv.all (fun lf ↦ retOkB st lf && stLeafOk lf) = true :=
  ⟨_, wSt, by decide +kernel⟩

/-- **The dispatch's leaf.** -/
theorem nx_ok : ∃ lv, run code jumpTargets encCuts nx.i nx.S = some lv ∧ lv.all (fun lf ↦ retOkB nx lf && nxLeafOk lf) = true :=
  ⟨_, wNx, by decide +kernel⟩

end

end ProverX64V3Clmul.Shim.ProgramNew.Enc
