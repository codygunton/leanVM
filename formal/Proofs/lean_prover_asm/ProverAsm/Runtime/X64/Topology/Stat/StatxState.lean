module

public import Bridge.ProverX64V3Clmul.Code.Runtime.TryStatx
public import Elf.X64.Sym.Walk
public import ProverAsm.Runtime.X64.Topology.Stat.State
public import ProverAsm.Heavy

/-!
# The code that uses `STATX_SAVED_STATE`

For the check of the linked file (`ELF-STATIC-USE`): the ingested `try_statx` names the static in five instructions,
each a memory operand that is the label's address relative to RIP. `TryStatx.lean` proves the function over the label's
address, so a check that each operand's address is the symbol's binds the proof to the file.
-/

namespace ProverAsm.Runtime.Topo.Stat

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- The label of a memory operand that is a label's address relative to RIP. -/
def ripLab (a : AddrExpr) : Option Label :=
  match a.base, a.idx, a.disp with
  | some .rip, none, .sub (.label l) .after_current_instruction => some l
  | _, _, _ => none

/-- The label whose memory a `mov` writes or a `movzx` reads, as `try_statx` uses its static. -/
def memLab : Directive → Option Label
  | .instr (.regular _ _ (.mov (.mem a) _)) => ripLab a
  | .instr (.regular _ _ (.movzx _ (.mem a))) => ripLab a
  | _ => none

/-- The directives of `code` that use the memory at `l`. -/
def usesOf (l : Label) (code : List Directive) : List Nat :=
  code.zipIdx.filterMap fun (d, i) ↦ if memLab d = some l then some i else none

end

public section

/-- **`try_statx` uses `STATX_SAVED_STATE`** in these five directives: two reads, three writes. -/
theorem statx_state_uses :
    usesOf statxStateLabel ProverX64V3Clmul.Runtime.TryStatx.code = [9, 39, 125, 170, 180] := by decide +kernel

#guard_axioms statx_state_uses

end

end ProverAsm.Runtime.Topo.Stat
