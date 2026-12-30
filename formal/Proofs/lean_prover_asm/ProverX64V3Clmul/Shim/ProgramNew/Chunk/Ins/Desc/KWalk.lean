module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.Iface
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Walk
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.Iface
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# The descent's start: the walk from `K`

From `K`: the empty map's `malloc` (the root `0`), or the descent at the root (`DC`). The edge's
checks, decided here (rule 14).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-- The descent's cuts' directives: the insert's and the child's load (`.LBB188_148 + 3`). -/
def dcuts : List Nat := cuts ++ [label_148Offset + 3]

sym_walk wK := run code jt dcuts K.i K.S

/-- `K → DC`: the counter, the root, its height. -/
def σKD : List (Nat × Sym) := [(75, .un .trunc .W32 (.var 76)), (80, .var 69), (83, .var 70)]

theorem ok_KD (L : Nat) : edgeOk2 σKD K (DC L) 11 wK.S1 [(0, 0, fsz)] = true := by
  unfold DC dret; split <;> decide +kernel

theorem ww_K1 : writesWithin wK.S1 [(0, 0, fsz)] = true := by decide +kernel

theorem cov_KD (L : Nat) : (K.dirty ++ [(0, 0, fsz)]).all (covered σKD [] K (DC L)) = true := by
  unfold DC dret; split <;> decide +kernel

theorem baseOk_K : Coll.BaseOk K = true := by decide +kernel

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
