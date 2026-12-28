module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.SplitMem

/-!
# A full leaf's split: the facts at its cuts

`SCtx`: the blocks loop's facts (`PBase`, the function holding the new node `81` besides the map's
nodes `ns`), the map's links and entries, the nodes but the leaf `n` (`80`, eleven entries) in
memory. At each cut, the leaf's and the new node's memory:

- `SP Q`: the context and `Q` of the leaf: `QSB` the leaf; `QC1`: and the right half's keys;
  `QC2`: and the right half;
- `QM1 i`, `QM2 i`: the half the key does not go into (`oHalf`), and the key's half (`xHalf`) with
  its keys (`QM1`), its keys and values (`QM2`) from the key's index on one slot up.

`SCtx.frame`: the context across writes on the call's stack, the leaf and the new node.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

/-- The middle entry `m` of `n` is the ghosts `96` (key) to `99` (`Vec`'s length), its length
within its capacity. -/
def MidG (n : FNode) (m : Nat) (g : Nat → BitVec 64) : Prop :=
  n.vals[m]? = some ((g 96).toNat, (g 97).toNat, (g 98).toNat, (g 99).toNat) ∧
    (g 99).toNat ≤ (g 97).toNat

/-- The keys of `l` at `b`'s key slots. -/
def KeysAt (d : DataMem) (b : BitVec 64) (l : List (Nat × Nat × Nat × Nat)) : Prop :=
  ∀ j (hj : j < l.length), UsizeAt d (off b (8 + 8 * j)) l[j].1

/-- The half the key goes into. -/
def xHalf (i : Nat) (n : FNode) (b : BitVec 64) : FNode :=
  if sgt i then n.rHalf (smid i) b else n.lHalf (smid i)

/-- The other half. -/
def oHalf (i : Nat) (n : FNode) (b : BitVec 64) : FNode :=
  if sgt i then n.lHalf (smid i) else n.rHalf (smid i) b

/-- The ghosts the context reads. -/
def ctxG : List Nat := loopGhosts ++ [80, 81]

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **The split's context**: the blocks loop's facts with the new node, the map, the leaf. -/
def SCtx (cj w : Nat) (ns : List FNode) (n : FNode) (g : Nat → BitVec 64) (d : MachineData) :
    Prop :=
  PBase rt r cj w ns [(g 81, 368)] g d ∧ Links ns (g 69) (g 70).toNat ∧
    entries ns = (g 71).toNat ∧ (∀ m ∈ ns, m.a ≠ n.a → m.At d.dmem) ∧ n ∈ ns ∧ n.a = g 80 ∧
    n.h = 0 ∧ n.vals.length = 11 ∧ g 81 ≠ 0

/-- **At a split cut**: the context, and `Q` of the leaf. -/
def SP (cj w : Nat) (Q : FNode → (Nat → BitVec 64) → DataMem → Prop) (g : Nat → BitVec 64)
    (d : MachineData) : Prop :=
  ∃ ns n, SCtx rt r cj w ns n g d ∧ Q n g d.dmem

end

/-- **The new node** (`SB`): the leaf. -/
def QSB (n : FNode) (_ : Nat → BitVec 64) (d : DataMem) : Prop := n.At d

/-- **The right half's keys copied** (`C1 i`): the leaf, the middle entry, the new node's keys,
`parent` and length. -/
def QC1 (i : Nat) (n : FNode) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  n.At d ∧ MidG n (smid i) g ∧ KeysAt d (g 81) (n.vals.drop (smid i + 1)) ∧ UsizeAt d (g 81) 0 ∧
    WordAt d (off (g 81) 362) 2 (10 - smid i)

/-- **The right half copied** (`C2 i`). -/
def QC2 (i : Nat) (n : FNode) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  n.At d ∧ MidG n (smid i) g ∧ (n.rHalf (smid i) (g 81)).At d

/-- **The key's half's keys moved** (`M1 i`). -/
def QM1 (i : Nat) (n : FNode) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  MidG n (smid i) g ∧ (oHalf i n (g 81)).At d ∧ (xHalf i n (g 81)).AtIns d (sidx i) true false

/-- **The key's half's keys and values moved** (`M2 i`, `E i`). -/
def QM2 (i : Nat) (n : FNode) (g : Nat → BitVec 64) (d : DataMem) : Prop :=
  MidG n (smid i) g ∧ (oHalf i n (g 81)).At d ∧ (xHalf i n (g 81)).AtIns d (sidx i) true true

/-! ## The context across writes -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- The function's blocks at the split: the stacked buffer, `bytecode.blocks`', the nodes' and the
new node. -/
abbrev sNb (r : Run) (cj : Nat) (ns : List FNode) (g : Nat → BitVec 64) (d : MachineData) :
    List HeapBlock :=
  (g 31, 128 * r.prog.length) :: bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++
    (flatBlocks ns ++ [(g 81, 368)])

/-- The leaf's and the new node's blocks. -/
abbrev sW (g : Nat → BitVec 64) : List HeapBlock := [(g 80, 368), (g 81, 368)]

/-- The blocks the function holds are distinct. -/
theorem RtIn.nodup {σ0 : RtState} {m0 : MachineData} {nb : List HeapBlock}
    {d : MachineData} (h : RtIn Tb rt σ0 m0 nb d) : nb.Nodup := by
  obtain ⟨-, σ, -, -, -, -, how, -⟩ := h
  exact how.1

theorem sctx_W {cj w : Nat} {ns : List FNode} {n : FNode} {g : Nat → BitVec 64}
    {d : MachineData} (h : SCtx rt r cj w ns n g d) :
    ∀ x ∈ sW g, x ∈ flatBlocks ns ++ [(g 81, 368)] := by
  obtain ⟨-, -, -, -, hn, hna, hh0, -⟩ := h
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · refine List.mem_append_left _ ?_
    have := node_mem_flat hn
    rwa [show n.size = 368 by simp [FNode.size, hh0], hna] at this
  · exact List.mem_append_right _ (by simp)

/-- **The context across writes** on the call's stack, the leaf and the new node, the ghosts it
reads kept. -/
theorem SCtx.frame (hr : r.Ok rt S) {cj w : Nat} {ns : List FNode} {n : FNode}
    {g g' : Nat → BitVec 64} {d d' : MachineData} (h : SCtx rt r cj w ns n g d)
    {R : BitVec 64 → Prop} (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem)
    (hdf : d'.df = d.df)
    (hR : ∀ a, R a → scratchRet r.m0 S a ∨ InRange (g 80) 368 a ∨ InRange (g 81) 368 a)
    (hg : ∀ j ∈ ctxG, g' j = g j) : SCtx rt r cj w ns n g' d' := by
  have hWF := sctx_W h
  obtain ⟨⟨hb, hcj, h67, h72, hlo, hhi, h74, h71, hvo⟩, hl, he, hat, hn, hna, hh0, h11, h81⟩ := h
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hnd : (((g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj) ++
      (flatBlocks ns ++ [(g 81, 368)])).Nodup := RtIn.nodup hrt
  have hsplit := List.nodup_append.mp hnd
  have hW : ∀ x ∈ sW g, x ∈ sNb r cj ns g d := fun x hx =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (hWF x hx))
  have hRW : ∀ a, R a → scratchRet r.m0 S a ∨ InRegions (sW g) a := by
    intro a ha
    rcases hR a ha with h | h | h
    · exact .inl h
    · exact .inr ⟨_, List.mem_cons_self, h⟩
    · exact .inr ⟨(g 81, 368), by simp, h⟩
  have hrt' := Coll.RtIn.write hr.2 hrt hs hk hdf fun a ha =>
    (hRW a ha).imp id fun ⟨x, hx, hin⟩ => ⟨x, hW x hx, hin⟩
  have hagB : AgreeBlks ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj) d.dmem d'.dmem := by
    intro b hb' t ht
    exact agree_other hr.2 hrt hW hs hRW (b := b) (List.mem_append_left _ hb')
      (fun hbW => hsplit.2.2 b hb' b (hWF b hbW) rfl) b List.mem_cons_self t ht
  have hbk' := blkG_of hb hagB hrt'
  have hF := (List.nodup_append.mp hsplit.2.1)
  have e : ∀ j, j ∈ ctxG → g' j = g j := hg
  have e80 : g' 80 = g 80 := e 80 (by decide)
  have e81 : g' 81 = g 81 := e 81 (by decide)
  have hbk'' : BlkG rt r cj (flatBlocks ns ++ [(g' 81, 368)]) g' d' := by
    rw [e81]
    exact blkG_ghosts (fun j hj => e j (List.mem_append_left _ (List.mem_append_left _ hj))) hbk'
  refine ⟨⟨hbk'', hcj, by rw [e 67 (by decide)]; exact h67,
    by rw [e 72 (by decide), e 31 (by decide)]; exact h72, hlo, hhi,
    by rw [e 74 (by decide), e 31 (by decide)]; exact h74, by rw [e 71 (by decide)]; exact h71, hvo⟩,
    by rw [e 69 (by decide), e 70 (by decide)]; exact hl, by rw [e 71 (by decide)]; exact he,
    fun m hm hma => ?_, hn, by rw [e80]; exact hna, hh0, h11, by rw [e81]; exact h81⟩
  refine (hat m hm hma).congr fun x hx t ht => ?_
  rw [List.mem_singleton] at hx
  subst hx
  have hmF : (m.a, m.size) ∈ flatBlocks ns := node_mem_flat hm
  refine agree_other hr.2 hrt hW hs hRW (b := (m.a, m.size))
    (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hmF))) (fun hbW => ?_)
    _ List.mem_cons_self t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hbW
  rcases hbW with h1 | h1
  · exact hma (by rw [hna]; exact congrArg Prod.fst h1)
  · exact hF.2.2 _ hmF _ (List.mem_singleton_self _) h1

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
