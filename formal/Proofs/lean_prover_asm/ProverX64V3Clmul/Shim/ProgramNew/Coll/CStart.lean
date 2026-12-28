module

public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CEdge
public import ProverX64V3Clmul.Shim.ProgramNew.Coll.CKit
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Loop

/-!
# `Program::new`'s collect: from `coll`

At `coll` the map is empty (no root), an empty tree (a root, no entry) or a tree of `L > 0`
entries. The code computes the `Vec`'s bytes `32 L` (`lenS`, `.LBB188_322` past `isize::MAX`: no
run reaches it, `L ≤ 2^14`); an empty map goes to the end (`zf0`; `z`, `zx 0` or `zd` to free an
empty tree's path), a non-empty one to the `Vec`'s allocation (`pa`).

- `tree_cases`: `TreeAt`'s two cases, with the ghosts.
- `cs_start`: the collect's state for an empty tree, after the leaf.
- `coll_step`: the walk from `coll`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Coll

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr ProverAsm.Statement.Build.X64
open ProverAsm.Bus.X64 (BTree.restBlocks BTree.Live BTree.Agree BTree.nodeBlocks)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (c_zero c_lt8 c_and7)
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

/-! ## The map's length -/

/-- The panic at `.LBB188_322`'s test of the length `x`: `32 x` past `isize::MAX - 7`, or
`x ≥ 2^59`. -/
abbrev p322S (x : Sym) : SBool :=
  .not (.cmp .eq .W8 (.bin .or .W8 (.bin .merge .W8 (.lit 9223372036854775800)
    (.ite (.and (.not (.cmp .ult .W64 (.bin .shl .W64 x (.lit 5)) (.lit 9223372036854775800)))
      (.not (.cmp .eq .W64 (.bin .shl .W64 x (.lit 5)) (.lit 9223372036854775800)))) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.bin .shr .W64 x (.lit 59))
      (.ite (.not (.cmp .eq .W64 (.bin .shr .W64 x (.lit 59)) (.lit 0))) (.lit 1) (.lit 0)))) (.lit 0))

theorem shl5_eval {v : BitVec 64} (h : v.toNat ≤ 2 ^ 14) :
    BinOp.apply .shl .W64 v (BitVec.ofNat 64 5) = BitVec.ofNat 64 (32 * v.toNat) := by
  have := shl5 (L := v.toNat) h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem shr59_eval {v : BitVec 64} (h : v.toNat ≤ 2 ^ 14) :
    BinOp.apply .shr .W64 v (BitVec.ofNat 64 59) = 0#64 := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 59) = 59 := by decide
  apply BitVec.eq_of_toNat_eq
  simp only [BinOp.apply, hc, low, ext, Width.bits, BitVec.setWidth_eq]
  show (v >>> 59).toNat = 0
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
    Nat.div_eq_of_lt (Nat.lt_of_le_of_lt h (by decide))]

section
variable [Kraken.Labels] {env : Env}

/-- **The panic at `.LBB188_322` is not taken** for a length below `2^14`. -/
theorem p322_false {x : Sym} (h : (x.eval env).toNat ≤ 2 ^ 14) : (p322S x).eval env = false := by
  have h32 : 32 * (x.eval env).toNat < 9223372036854775800 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 32 h) (by decide)
  have h64 : 32 * (x.eval env).toNat < 2 ^ 64 := Nat.lt_trans h32 (by decide)
  have hC : 9223372036854775800 % 2 ^ 64 = 9223372036854775800 := by decide
  have hlt : CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (x.eval env) (BitVec.ofNat 64 5))
      (BitVec.ofNat 64 9223372036854775800) = true := by
    rw [shl5_eval h]
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h64, hC]
    exact decide_eq_true h32
  have heq : CmpOp.apply .eq .W64 (BinOp.apply .shl .W64 (x.eval env) (BitVec.ofNat 64 5))
      (BitVec.ofNat 64 9223372036854775800) = false := by
    rw [shl5_eval h]
    simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
    rw [beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64, hC] at this
    exact Nat.ne_of_lt h32 this
  simp only [SBool.eval, Sym.eval, hlt, heq, shr59_eval h]
  decide

/-- The length: `0` with no root, `32(%rsp)` otherwise. -/
theorem len_eval {n : Nat} (h : (env.vars 69 = 0 ∧ n = 0) ∨ (env.vars 69 ≠ 0 ∧ env.vars 71 = BitVec.ofNat 64 n)) :
    lenS.eval env = BitVec.ofNat 64 n := by
  rcases h with ⟨h0, rfl⟩ | ⟨h0, h1⟩
  · simp [SBool.eval, Sym.eval, h0, CmpOp.apply, BinOp.apply, low, ext]
  · have : (BinOp.apply .and .W64 (env.vars 69) (env.vars 69) == BitVec.ofNat 64 0) = false := by
      rw [beq_eq_false_iff_ne]
      simpa [BinOp.apply, low, ext] using h0
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
    rw [this]
    exact h1

end

/-! ## `TreeAt`'s cases -/

theorem tree_cases {d : DataMem} {g : Nat → BitVec 64} {t : Option PNode}
    (htr : TreeAt d (g 69).toNat (g 70).toNat (g 71).toNat t) (h71 : (g 71).toNat ≤ 2 ^ 14) :
    (t = none ∧ g 69 = 0 ∧ g 71 = 0) ∨
      ∃ t0, t = some t0 ∧ g 69 = t0.addr ∧ g 69 ≠ 0 ∧ g 71 = BitVec.ofNat 64 t0.count ∧
        t0.count ≤ 2 ^ 14 ∧ PShape d (g 70).toNat none t0 := by
  cases t with
  | none =>
    obtain ⟨h1, h2⟩ := htr
    exact .inl ⟨rfl, BitVec.eq_of_toNat_eq (by simpa using h1),
      BitVec.eq_of_toNat_eq (by simpa using h2)⟩
  | some t0 =>
    obtain ⟨h1, h2, h3, h4⟩ := htr
    refine .inr ⟨t0, rfl, BitVec.eq_of_toNat_eq h1, fun h => h2 (by rw [h]; rfl), ?_, by omega, h4⟩
    rw [h3, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-! ## The collect's state at the start -/

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **The collect's state for an empty tree** after a leaf that writes the frame alone. -/
theorem cs_start (hr : r.Ok rt S) (hS : fsz ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S A P g st) (hA0 : A.rs[0]? = some (17, fsz + 8)) {cj : Nat} {t : PNode} {h : Nat}
    (hb : PhaseG rt r cj t.blocks g st.data) (hsh : PShape st.data.dmem h none t)
    (hc0 : t.count = 0) (hh : h < 2 ^ 64) {Sl : SState} {d' : MachineData}
    (hm : Match (A.envAt r.k g st.data) Sl d') (hw : writesWithin Sl [(0, 0, fsz)] = true)
    {g' : Nat → BitVec 64} (hg : ∀ j ∈ phGhosts, g' j = g j) (h77 : g' 77 = 0) :
    CS rt r cj t h st.data.dmem 0 [] (BTree.nodeBlocks progGeom t) g' d' := by
  obtain ⟨hs, hk, hdf⟩ := Chunk.leaf_mem hr hS hA hA0 hm (.inl rfl) hw
  have hp := phaseG_stack hr hb hs hk hdf fun _ h => h
  have hent : t.entries = [] := List.eq_nil_of_length_eq_zero (by rw [entries_length, hc0])
  have hperm : t.blocks.Perm (collNb (BTree.nodeBlocks progGeom t) t t.count (g' 73)) := by
    have hv : vecBlock 32 t.count (g' 73).toNat = [] := by rw [hc0]; rfl
    simp only [collNb, hv, hent, List.flatMap_nil, List.append_nil]
    have := blocks_perm t
    rwa [hent, List.flatMap_nil, List.append_nil] at this
  have hrt := hb.1.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨phaseG_ghosts hg ⟨blkG_perm hp.1 hperm, hp.2⟩, hsh, by rw [h77, hc0]; rfl, by omega,
    Nat.zero_le _, fun b => ?_, fun b hbn i hi => ?_, fun i hi => by simp at hi, fun i hi => ?_,
    by unfold NoWrap; rw [hc0]; exact Nat.le_of_lt (g' 73).isLt, ?_, hh⟩
  · rw [ProverAsm.Bus.X64.BTree.restBlocks_zero]
    exact ⟨fun h => ⟨h, List.not_mem_nil⟩, fun h => h.1⟩
  · have hx : b ∈ (g 31, 128 * r.prog.length) ::
        bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++ t.blocks :=
      List.mem_cons_of_mem _ (List.mem_append_right _ ((blocks_perm t).mem_iff.mpr
        (List.mem_append_left _ hbn)))
    exact RtIn.agree hr.2 hrt hs (fun _ h => h) b hx i hi
  · rw [hc0] at hi; omega
  · rw [ProverAsm.Bus.X64.BTree.restBlocks_zero]
    obtain ⟨-, σ, -, -, -, -, ⟨hnd, -⟩, -, -⟩ := hrt
    have h1 := (List.nodup_append.mp hnd).2.1
    exact ((List.Perm.nodup_iff (blocks_perm t)).mp h1).sublist (List.sublist_append_left _ _)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Coll
