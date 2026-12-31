module

public import ProverAsm.Runtime.X64.Topology.HashSet.Model
public import ProverAsm.Runtime.X64.Topology.HashSet.RehashState
public import ProverAsm.Runtime.X64.Topology.PerfCores.State

/-!
# `perf_cores`: the hash set in the frame

The set is at the frame's offset `328`: its control bytes' address, its mask, the room left and the count. `SetHeld` is
a state that holds a set: the blocks of its strings (`strB`), its table's block and the blocks `Lx` besides. The bytes
of the empty table are a constant of the image that no code of `perf_cores` reads, and `SetIn` says nothing of them.
`empty_set` is the set before the first insert.
-/

namespace ProverAsm.Runtime.Topo.PerfCores

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk
open NativeRustcX64.Sym (addr_add)
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable
open ProverAsm.Runtime.Topo.HashSet hiding mul8 and_high
open ProverAsm.Runtime.Topo.HashSet.Rehash (TabMem oldAt ctrl_eq bucket_base)

@[expose] public section

/-- The strings' blocks of the buckets `l`. -/
def strB (t : SetTab) (l : List Nat) : List Blk := l.flatMap fun i ↦ bufBlk (t.key i).ptr (t.key i).cap

/-- The set's place in the frame. -/
abbrev setAddr (m0 : MachineData) : BitVec 64 := HashSet.fr fsz m0 + BitVec.ofNat 64 328

/-- **A state that holds a set**, the blocks `Lx` besides, and the words `ex`. -/
def SetHeld [Kraken.Labels] (rt : Runtime) (S : Nat) (σ0 : RtState) (tb : BitVec 64) (R : List Blk) (m0 : MachineData)
    (Lx : List Blk) (ex : List (Nat × BitVec 64)) (m : MachineData) : Prop :=
  ∃ σ ctrl t, Cr rt S σ0 tb R m0 8 σ (strB t t.fullList ++ (setBlk ctrl t ++ Lx)) ex m ∧
    SetIn m.dmem (setAddr m0) ctrl t ∧ SetOk t

end

public section

variable {d : DataMem} {a ctrl : BitVec 64} {t : SetTab}

/-- The table's block, by offsets from its start. -/
theorem tabMem_of_at (h : SetAt d a ctrl t) : TabMem d (oldAt ctrl t) (t.mask + 1) t where
  ctrlB j hj := by
    rw [← addr_add, ← ctrl_eq]
    exact h.ctrlBytes j (by unfold ctrlLen; omega)
  elems i hi hf := by
    rw [← bucket_base (by omega), ← ctrl_eq]
    exact h.elems i (by omega) hf

/-- **The empty set**, by its four words. -/
theorem empty_set (h0 : WordAt d a 8 ctrl.toNat) (h1 : WordAt d (a + 8#64) 8 0) (h2 : WordAt d (a + 16#64) 8 0)
    (h3 : WordAt d (a + 24#64) 8 0) :
    SetIn d a ctrl (Topo.fresh 0) ∧ SetOk (Topo.fresh 0) ∧ (Topo.fresh 0).fullList = [] := by
  have hF := Filled.fresh (mask := 0) ⟨0, rfl⟩ (.inl rfl)
  have hs : setStrs (Topo.fresh 0) = [] := hF.strs.eq_nil
  exact ⟨⟨h0, h1, h2, h3, fun h ↦ (h rfl).elim⟩,
    ⟨hF.shape, .inl rfl, hF.noDel, by rw [count_none_length, hs]; rfl, rfl⟩, List.map_eq_nil_iff.mp hs⟩

end

end ProverAsm.Runtime.Topo.PerfCores
