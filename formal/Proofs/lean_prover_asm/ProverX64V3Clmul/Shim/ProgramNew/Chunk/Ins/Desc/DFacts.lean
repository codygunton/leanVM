module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.Iface
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Malloc

/-!
# The descent's facts across a step

`PBase` and the nodes' memory across a leaf that writes the frame alone (`pbase_leaf`) and for
ghosts that agree on the loop's (`pbase_of_ghosts`); the loop's facts `PLoop` from the descent's
(`ploop_of`); the key's entry's address (`ent_alias`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels] {rt : Runtime} {r : Run}

/-- `PBase` for ghosts that agree on the loop's. -/
theorem pbase_of_ghosts {cj w : Nat} {ns : List FNode} {ex : List HeapBlock} {g g' : Nat → BitVec 64}
    {d : MachineData} (hg : ∀ j ∈ loopGhosts, g' j = g j) (h : PBase rt r cj w ns ex g d) :
    PBase rt r cj w ns ex g' d := by
  have e : ∀ j, j ∈ loopGhosts → g' j = g j := hg
  obtain ⟨hb, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨blkG_ghosts (fun j hj => e j (List.mem_append_left _ hj)) hb, h1, ?_, ?_, h4, h5, ?_, ?_,
    h8⟩
  · rw [e 67 (by decide)]; exact h2
  · rw [e 72 (by decide), e 31 (by decide)]; exact h3
  · rw [e 74 (by decide), e 31 (by decide)]; exact h6
  · rw [e 71 (by decide)]; exact h7

/-- **The loop's facts** from the descent's: the map the nodes `ns`. -/
theorem ploop_of {cj w : Nat} {ns : List FNode} {g : Nat → BitVec 64} {d : MachineData}
    (hB : PBase rt r cj w ns [] g d) (hl : Links ns (g 69) (g 70).toNat)
    (he : entries ns = (g 71).toNat) (hat : ∀ m ∈ ns, m.At d.dmem) :
    PLoop rt r cj w ns g d ∧ loW cj < w ∧ VecsOk ns (w - 1 - loW cj) := by
  obtain ⟨hb, hcj, h67, h72, hlo, hhi, h74, hlen, hvo⟩ := hB
  rw [List.append_nil] at hb
  exact ⟨⟨hb, hcj, h67, h72, hlo.le, hhi, h74, .inr ⟨hl, hat, he⟩, by omega, hvo.mono (by omega)⟩,
    hlo, hvo⟩

end

/-- The key's entry's address less `96`, as `PG`'s alias computes it: node `a`, index `i`. -/
theorem ent_alias (a : BitVec 64) (i : Nat) :
    BinOp.apply .add .W64 a (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 i)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 i) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
      a + BitVec.ofNat 64 (96 + 24 * i) + BitVec.ofInt 64 (-96) := by
  have h1 : BitVec.ofNat 64 (96 + 24 * i) + BitVec.ofInt 64 (-96) = BitVec.ofNat 64 (24 * i) := by
    rw [BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 96), BitVec.add_assoc,
      show BitVec.ofNat 64 96 + BitVec.ofInt 64 (-96) = 0 by decide]
    exact BitVec.add_zero _
  rw [Chunk.add64, Chunk.add64, Chunk.mul64, Chunk.mul64, BitVec.add_assoc, h1, ← BitVec.ofNat_mul,
    ← BitVec.ofNat_add, ← BitVec.ofNat_mul]
  congr 2
  omega

/-- A small literal's value. -/
theorem toNat_small {i : Nat} (h : i ≤ 1000) : (BitVec.ofNat 64 i).toNat = i := by
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))

theorem size_ge (n : FNode) : 368 ≤ n.size := by unfold FNode.size; split <;> omega

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

omit [Host] in
/-- A node of the map: one of the function's blocks. -/
theorem node_nb {cj : Nat} {ns : List FNode} {ex : List HeapBlock} {g : Nat → BitVec 64}
    {d : MachineData} {n : FNode} (hn : n ∈ ns) :
    (n.a, n.size) ∈ (g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++ (flatBlocks ns ++ ex) :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ (node_mem_flat hn)))

/-- **`PBase` and the nodes' memory across a leaf that writes the frame alone.** -/
theorem pbase_leaf (hr : r.Ok rt S) (hS : fsz ≤ S) {c : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S c P g st) (hc0 : c.rs[0]? = some (17, fsz + 8)) {Sy : SState} {d' : MachineData}
    (hm : Match (c.envAt r.k g st.data) Sy d') {lim : List (Nat × Nat × Nat)}
    (hlim : lim = [(0, 0, fsz)] ∨ lim = []) (hw : writesWithin Sy lim = true) {cj w : Nat}
    {ns : List FNode} {ex : List HeapBlock} {g' : Nat → BitVec 64}
    (hB : PBase rt r cj w ns ex g' st.data) (hat : ∀ m ∈ ns, m.At st.data.dmem) :
    PBase rt r cj w ns ex g' d' ∧ ∀ m ∈ ns, m.At d'.dmem := by
  obtain ⟨hs, hk, hdf⟩ := Chunk.leaf_mem hr hS hA hc0 hm hlim hw
  obtain ⟨hb, h1⟩ := hB
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have ha := Coll.RtIn.agree hr.2 hrt hs fun _ h => h
  refine ⟨⟨Coll.blkG_congr hb ha (Coll.RtIn.stack hr.2 hrt hs hk hdf fun _ h => h), h1⟩,
    fun m hm => (hat m hm).congr fun b hb => ?_⟩
  rw [List.mem_singleton] at hb
  subst hb
  exact ha _ (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_append_left _ (node_mem_flat hm))))

end

end

#guard_axioms pbase_leaf

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
