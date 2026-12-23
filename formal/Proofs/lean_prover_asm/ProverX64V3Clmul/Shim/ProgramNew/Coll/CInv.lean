module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.SortEdge
public import ProverX64V3Clmul.Shim.ProgramNew.Coll.Tree
public import ProverAsm.Bus.X64.BTree.Descent

/-!
# `Program::new`'s collect: the state the loop carries

From `coll` the code moves the map's entries into the `Vec` through an inline
`IntoIter::dying_next`, whose model is `BTree`'s at `progGeom` (`Tree.lean`). Every cut of the
collect carries `CS`: the blocks' loop (`PhaseG`) with the function holding the live nodes `live`,
the entries' buffers and the `Vec`'s; the map `t` of height `h` as it was at `coll` in the memory `D`
(`PShape`), its `count` the `Vec`'s capacity `L` (ghost `77`); after `k` entries moved, `F` of the
front's path freed, the live nodes those of `restBlocks t k` not in `F`, as in `D`; the `Vec`'s
buffer (ghost `73`) holding the first `k` entries.

- `phaseG_write`: the loop's facts across writes on the stack and in the blocks besides the loop's.
- `nb_facts`, `nb_apart`: a block the function holds is live, mapped, not at `0`; two are apart.
- `frontAt_all`: the live shape after any `k ≤ count` entries, in `D`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Bus.X64 (BTree.restBlocks BTree.Live BTree.Agree BTree.FrontAt BTree.ShapeAt)

set_option Elab.async false

@[expose] public section

/-! ## The blocks the function holds -/

/-- The collect's blocks besides the loop's: the live nodes, the entries' buffers, the `Vec`'s. -/
def collNb (live : List HeapBlock) (t : PNode) (L : Nat) (buf : BitVec 64) : List HeapBlock :=
  live ++ (t.entries.flatMap valBlock ++ vecBlock 32 L buf.toNat)

section
variable [Kraken.Labels] (rt : Runtime) (r : Run)

/-- **The collect's state** after `k` entries moved, `F` freed (see the module's docstring). -/
def CS (cj : Nat) (t : PNode) (h : Nat) (D : DataMem) (k : Nat) (F live : List HeapBlock)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  PhaseG rt r cj (collNb live t t.count (g 73)) g d ∧ PShape D h none t ∧
    g 77 = BitVec.ofNat 64 t.count ∧ t.count ≤ 2 ^ 14 ∧ k ≤ t.count ∧
    (∀ b, b ∈ live ↔ BTree.Live (BTree.restBlocks progGeom t k) F b) ∧
    BTree.Agree live D d.dmem ∧ ElemsAt d.dmem (g 73).toNat (t.entries.take k) ∧
    Mapped d.dmem (g 73) (32 * t.count) ∧ NoWrap (g 73) (32 * t.count)

end

/-! ## The loop's facts across writes -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **A block the function holds**: live, data memory, not wrapping, not at `0`, nonempty. -/
theorem nb_facts {nb : List HeapBlock} {d : MachineData} (h : RtIn rt r.σ0 r.m0 nb d)
    {x : HeapBlock} (hx : x ∈ nb) :
    ∃ σ : RtState, x ∈ σ.live ∧ Mapped d.dmem x.1 x.2 ∧ NoWrap x.1 x.2 ∧ x.1 ≠ 0 ∧ 0 < x.2 ∧
      x.1.toNat + x.2 < 2 ^ 64 := by
  obtain ⟨-, σ, hrt, -, -, -, ⟨-, how⟩, -, -⟩ := h
  have hl := (how x hx).2.1
  obtain ⟨h1, h2, h3, -, h5, h6⟩ := hrt.2.1.1.2.2 x hl
  exact ⟨σ, hl, h1, h2, h3, h5, h6⟩

/-- **Two blocks the function holds**, at different places of its list, are apart. -/
theorem nb_apart {nb : List HeapBlock} {d : MachineData} (h : RtIn rt r.σ0 r.m0 nb d)
    {x y : HeapBlock} (hx : x ∈ nb) (hy : y ∈ nb) (hne : x ≠ y) : Apart x.1 x.2 y.1 y.2 := by
  obtain ⟨-, σ, hrt, -, -, -, ⟨-, how⟩, -, -⟩ := h
  exact pairwise_apart hrt.2.1.1.2.1 (how x hx).2.1 (how y hy).2.1 hne

/-- **The loop's facts across writes** on the stack and in blocks besides the loop's. -/
theorem phaseG_write (hr : r.Ok rt S) {cj : Nat} {ex : List HeapBlock} {g : Nat → BitVec 64}
    {d d' : MachineData} (h : PhaseG rt r cj ex g d) {R : BitVec 64 → Prop}
    (hs : SameOutside d.dmem d'.dmem R) (hk : Kept d.dmem d'.dmem) (hdf : d'.df = d.df)
    (hR : ∀ a, R a → scratchRet r.m0 S a ∨ InRegions ex a) : PhaseG rt r cj ex g d' := by
  obtain ⟨hb, h2⟩ := h
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hrt0 := hrt
  obtain ⟨-, σ0, -, -, -, -, ⟨hnd, -⟩, -, -⟩ := hrt0
  set base := (g 31, 128 * r.prog.length) ::
    bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj with hbase
  have hR' : ∀ a, R a → scratchRet r.m0 S a ∨ InRegions (base ++ ex) a := fun a ha =>
    (hR a ha).imp_right fun ⟨b, hb, hin⟩ => ⟨b, List.mem_append_right _ hb, hin⟩
  refine ⟨blkG_congr2 hb (fun b hb' i hi => hs _ fun ha => ?_) (RtIn.write hr.2 hrt hs hk hdf hR'),
    h2⟩
  have hbn : b ∈ base ++ ex := List.mem_append_left _ hb'
  obtain ⟨-, -, -, -, -, hlt⟩ := nb_facts hrt hbn
  rcases hR _ ha with hst | ⟨x, hx, hin⟩
  · obtain ⟨-, σ, -, -, -, -, ⟨-, how⟩, hnf, -⟩ := hrt
    exact live_off_stack hr.2 hnf (how b hbn).2.1 hi hst
  · have hxn : x ∈ base ++ ex := List.mem_append_right _ hx
    have hne : b ≠ x := fun he => (List.nodup_append.mp hnd).2.2 _ hb' _ hx he
    obtain ⟨-, -, -, hnwx, -, -, -⟩ := nb_facts hrt hxn
    exact not_inRange_of_apart (by unfold NoWrap; omega) hnwx (nb_apart hrt hbn hxn hne) hi hin

end

/-! ## The map's live shape -/

open ProverAsm.Bus.X64 in
/-- **The live shape after any `k ≤ count` entries**, in the memory of the map's shape. -/
theorem frontAt_all {D : DataMem} {h : Nat} {t : PNode} (hS : BTree.ShapeAt progGeom D h none t) :
    ∀ k ≤ t.count, BTree.FrontAt progGeom D h none t k
  | 0, _ => (BTree.frontAt_zero t h none).mpr hS
  | k + 1, hk => BTree.frontAt_succ t h k none (frontAt_all hS k (by omega)) (by simp; omega)

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
