module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CAlloc

/-!
# `Program::new`'s collect: loads from the live nodes, the lazy root's descent

- `cs_load`, `cs_word`: a load from a region at a live node reads the map's memory at `coll`.
- `cs_none`: the collect's state across a leaf that writes nothing.
- `rd_step`, `rx_mid`, `rx7_step`: the lazy root's descent to the first leaf (`rt`), a step at a
  time while the steps done are below the height's low three bits, then by eight.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Bus.X64 (BTree.restBlocks BTree.Live BTree.Agree BTree.nodeBlocks BTree.NodeD
  BTree.frontEdge BTree.nodeD_succ BTree.nodeD_zero)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (c_zero c_lt8 c_and7 gOf_some gOf_none load_usize
  load_word sb_not)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-! ## Loads -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run} {cj : Nat} {t : PNode} {hh : Nat} {D : DataMem}
  {k : Nat} {F live : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData}

/-- A live node's bytes read as at `coll`. -/
theorem cs_agree (hcs : CS rt r cj t hh D k F live g d) {b : HeapBlock}
    (hb : BTree.Live (BTree.restBlocks progGeom t k) F b) {o n : Nat} (hon : o + n ≤ b.2) :
    ∀ i < n, d.dmem.get? (off b.1 o + BitVec.ofNat 64 i) = D.get? (off b.1 o + BitVec.ofNat 64 i) :=
  fun i hi => by
    rw [off, Repr.addr_add]
    exact hcs.2.2.2.2.2.2.1 b ((hcs.2.2.2.2.2.1 b).mpr hb) _ (by omega)

/-- **A load of a `usize` from a live node.** -/
theorem cs_load (hcs : CS rt r cj t hh D k F live g d) {b : HeapBlock}
    (hb : BTree.Live (BTree.restBlocks progGeom t k) F b) {A : Cut2} {kk q n o v : Nat}
    (hq : (A.regions g)[q]? = some (b.1, n)) (ho : o + 8 ≤ b.2) (hu : UsizeAt D (off b.1 o) v) :
    (A.envAt kk g d).load q o 8 = BitVec.ofNat 64 v :=
  load_usize (by
    rw [Env.base_eq (env := A.envAt kk g d) hq]
    exact ProverAsm.Bus.X64.UsizeAt.of_eq hu (cs_agree hcs hb ho))

/-- **A load of a 16-bit word from a live node.** -/
theorem cs_word (hcs : CS rt r cj t hh D k F live g d) {b : HeapBlock}
    (hb : BTree.Live (BTree.restBlocks progGeom t k) F b) {A : Cut2} {kk q n o v : Nat}
    (hq : (A.regions g)[q]? = some (b.1, n)) (ho : o + 2 ≤ b.2) (hu : WordAt D (off b.1 o) 2 v)
    (hv : v < 2 ^ 16) :
    (A.envAt kk g d).load q o 2 = BitVec.ofNat 64 v :=
  load_word (by decide) (by
    rw [Env.base_eq (env := A.envAt kk g d) hq]
    exact ProverAsm.Runtime.WordAt.of_agree hu (cs_agree hcs hb ho)) hv

/-- A live node is a block the function holds. -/
theorem cs_nb (hcs : CS rt r cj t hh D k F live g d) {b : HeapBlock}
    (hb : BTree.Live (BTree.restBlocks progGeom t k) F b) :
    b ∈ (g 31, 128 * r.prog.length) :: bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++
      collNb live t t.count (g 73) :=
  List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _
    ((hcs.2.2.2.2.2.1 b).mpr hb)))

/-- The function's blocks at the collect. -/
theorem cs_rt (hcs : CS rt r cj t hh D k F live g d) :
    RtIn True rt r.σ0 r.m0 ((g 31, 128 * r.prog.length) ::
      bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj ++ collNb live t t.count (g 73)) d :=
  hcs.1.1.2.2.2.2.2.2.2.2.2.2.2

/-- **The collect's state across a leaf that writes nothing**, ghosts kept. -/
theorem cs_none (hr : r.Ok rt S) (hS : fsz ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : r.At S A P g st) (hA0 : A.rs[0]? = some (17, fsz + 8))
    (hcs : CS rt r cj t hh D k F live g st.data) {Sl : SState} {d' : MachineData}
    (hm : Match (A.envAt r.k g st.data) Sl d') (hw : writesWithin Sl [] = true)
    {g' : Nat → BitVec 64} (hg : ∀ j ∈ vecGhosts, g' j = g j) :
    CS rt r cj t hh D k F live g' d' := by
  obtain ⟨hs, hk, hdf⟩ := Chunk.leaf_mem hr hS hA hA0 hm (.inr rfl) hw
  exact cs_ghosts hg (cs_stack hr hcs hs hk hdf fun _ h => h)

/-- **The collect's state across a leaf that writes the frame**, ghosts kept. -/
theorem cs_frame (hr : r.Ok rt S) (hS : fsz ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {st : MachineState}
    (hA : r.At S A P g st) (hA0 : A.rs[0]? = some (17, fsz + 8))
    (hcs : CS rt r cj t hh D k F live g st.data) {Sl : SState} {d' : MachineData}
    (hm : Match (A.envAt r.k g st.data) Sl d') (hw : writesWithin Sl [(0, 0, fsz)] = true)
    {g' : Nat → BitVec 64} (hg : ∀ j ∈ vecGhosts, g' j = g j) :
    CS rt r cj t hh D k F live g' d' := by
  obtain ⟨hs, hk, hdf⟩ := Chunk.leaf_mem hr hS hA hA0 hm (.inl rfl) hw
  exact cs_ghosts hg (cs_stack hr hcs hs hk hdf fun _ h => h)

end

/-! ## Ghosts and conditions -/

theorem bnf {b : Bool} (h : (!b) = false) : b = true := by cases b <;> simp_all

theorem bnt {b : Bool} (h : (!b) = true) : b = false := by cases b <;> simp_all


/-- A ghost an edge does not give. -/
theorem gOf_keep [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat}
    (h : (σ.map (·.1)).contains j = false) : gOf σ env j = env.vars j := by
  refine gOf_none (ProverAsm.Bus.X64.LayoutOf.DyingNext.lookup_none fun q hq he => ?_)
  have : (σ.map (·.1)).contains j = true := List.contains_iff_mem.mpr (List.mem_map.mpr ⟨q, hq, he⟩)
  rw [this] at h
  cases h

/-- `x + 1` of a value below `2^64 - 1`. -/
theorem inc_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (BinOp.apply .add .W64 x (BitVec.ofNat 64 1)).toNat = x.toNat + 1 := by
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

/-- `addq $-8` of a value at least `8`. -/
theorem dec8_toNat {x : BitVec 64} (h : 8 ≤ x.toNat) :
    (BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551608) x).toNat = x.toNat - 8 :=
  ProverAsm.Bus.X64.LayoutOf.DyingNext.add_neg8 h

/-- `x - y` of `y ≤ x`. -/
theorem sub_toNat' {x y : BitVec 64} (h : y.toNat ≤ x.toNat) :
    (BinOp.apply .sub .W64 x y).toNat = x.toNat - y.toNat :=
  ProverAsm.Bus.X64.LayoutOf.DyingNext.sub_toNat h

section
variable [Kraken.Labels] {env : Env}

/-- The step loop's test, `incq; cmpq`. -/
theorem c_succ (a b : Nat) (h : (env.vars b).toNat + 1 < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.var a) (.bin .add .W64 (.var b) (.lit 1))).eval env =
      decide ((env.vars a).toNat = (env.vars b).toNat + 1) := by
  rw [c_eq]
  simp only [Sym.eval]
  by_cases hq : (env.vars a).toNat = (env.vars b).toNat + 1
  · rw [decide_eq_true hq]
    exact decide_eq_true (BitVec.eq_of_toNat_eq (by rw [hq, inc_toNat h]))
  · rw [decide_eq_false hq]
    exact decide_eq_false fun he => hq (by rw [he, inc_toNat h])

/-- The loop by eight's test, `addq $-8; jne`. -/
theorem c_sub8 (a : Nat) (h : 8 ≤ (env.vars a).toNat) :
    (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551608) (.var a)) (.lit 0)).eval env =
      decide ((env.vars a).toNat - 8 = 0) := by
  rw [c_eq]
  simp only [Sym.eval]
  by_cases hq : (env.vars a).toNat - 8 = 0
  · rw [decide_eq_true hq]
    exact decide_eq_true (BitVec.eq_of_toNat_eq (by rw [dec8_toNat h, hq]; rfl))
  · rw [decide_eq_false hq]
    exact decide_eq_false fun he => hq (by have := congrArg BitVec.toNat he; rw [dec8_toNat h] at this; exact this)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
