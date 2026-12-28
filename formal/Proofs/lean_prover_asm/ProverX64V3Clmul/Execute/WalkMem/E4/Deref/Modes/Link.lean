module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.HeldLk
public import ProverX64V3Clmul.Execute.WalkMem.E1.Arith
public import ProverX64V3Clmul.Execute.WalkMem.Leaf
public import ProverX64V3Clmul.Execute.WalkMem.MemCallLk
public import ProverX64V3Clmul.Execute.WalkMem.StepTrans
public import ProverX64V3Clmul.Field.Inv.Ops

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `Mem::link`

`Cell` with neither cell written: `Mem::link(ma, a2, a3)` (`5259`), then the bumps (`5260`,
`5262`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Execute.WalkMem

open ProverX64V3Clmul.Execute.SegWalk (u32Arg)

@[expose] public section

variable [Host] {c : Ctx} {s0 s : LS} {L : Nat} {m0 : MachineData} {o1 a2 a3 : Nat}

omit [Host] in
/-- `Mem::link`'s pools are among the walk's read-only data. -/
theorem memLinkPools_mem [Kraken.Labels] :
    ∀ r ∈ HashTable.poolRegions memLinkPools, r ∈ roData := by
  intro r hr
  simp only [HashTable.poolRegions, memLinkPools, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false, SegWalk.poolBytes, List.length_append, List.length_replicate] at hr
  rcases hr with rfl | rfl
  · exact List.mem_append_left _ (List.mem_append_right _ (by simp [addrOf]))
  · exact List.mem_append_left _ (List.mem_append_right _ (by simp [addrOf]))

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
