module

public import ProverAsm.Contract.Layout.Build
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The build's arguments are determined by the memory

**`BuildArgs.At.fields`**: two `BuildArgs` that hold at the same place of the same memory have the same execution, program and steps. They can differ in the names of what the memory does not
determine (`pages` past the last page, `inputs`).
-/

namespace ProverAsm.Contract.Layout

open NativeRustcX64 LeanVM.Parameters LeanVM.Semantics LeanVM.Prover ProverAsm.Runtime
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

@[expose] public section

/-- **`a` and `b` say the same of the execution, the program and the steps.** -/
structure SameFields (a b : BuildArgs) : Prop where
  mem : a.mem = b.mem
  trace : a.trace = b.trace
  bytecodeCount : a.bytecodeCount = b.bytecodeCount
  counts : a.counts = b.counts
  cycles : a.cycles = b.cycles
  memUsed : a.memUsed = b.memUsed
  prog : a.prog = b.prog
  blocks : a.blocks = b.blocks

end

public section

variable {d : DataMem} {a : BitVec 64}

theorem usize_unique {n n' : Nat} (h : UsizeAt d a n) (h' : UsizeAt d a n') : n = n' :=
  (ProverAsm.Bus.X64.wordAt_of_usizeAt h).2.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt h').2

theorem U32At.unique {n n' : Nat} (h : U32At d a n) (h' : U32At d a n') : n = n' := h.2.symm.trans h'.2

theorem vec_unique {p p' : BitVec 64} {n n' : Nat} (h : VecAt d a p n) (h' : VecAt d a p' n') : p = p' ∧ n = n' := by
  obtain ⟨_, -, h1, h2, -⟩ := h
  obtain ⟨_, -, h1', h2', -⟩ := h'
  exact ⟨BitVec.eq_of_toNat_eq (usize_unique h1 h1'), usize_unique h2 h2'⟩

/-- Bytes at one place, of one length, are one list. -/
theorem bytes_unique {l l' : List UInt8} (h : BytesAt d a l) (h' : BytesAt d a l') (hl : l.length = l'.length) : l = l' :=
  List.ext_getElem hl fun i h1 h2 ↦ Option.some.inj ((h i h1).symm.trans (h' i h2))

/-- A word's bytes at a place are that word. -/
theorem usizeAt_of_wordBytes {w : UInt64} (h : BytesAt d a (LeanVM.Protocol.KeccakHash.wordBytes w)) : UsizeAt d a w.toNat :=
  ⟨w.toNat_lt, by rwa [show w.toNat.toUInt64 = w from UInt64.ofNat_toNat]⟩

theorem kBytes_unique {x y : K} (h : BytesAt d a x.toBytes) (h' : BytesAt d a y.toBytes) : x = y := by
  have := UInt64.toNat_inj.mp (usize_unique (usizeAt_of_wordBytes h) (usizeAt_of_wordBytes h'))
  cases x; cases y
  exact congrArg _ this

/-- A part of a list of bytes. -/
theorem bytes_mid {l l1 l2 : List UInt8} (h : BytesAt d a (l1 ++ l ++ l2)) : BytesAt d (a + BitVec.ofNat 64 l1.length) l := fun i hi ↦ by
  have := h (l1.length + i) (by simp only [List.length_append]; omega)
  rw [ProverAsm.Runtime.add_ofNat_add, this, List.getElem_append_left (by simp only [List.length_append]; omega),
    List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]

theorem eBytes_unique {x y : E} (h : BytesAt d a x.toBytes) (h' : BytesAt d a y.toBytes) : x = y := by
  have e0 : ∀ z : E, z.toBytes = [] ++ (z.limb 0).toBytes ++ ((z.limb 1).toBytes ++ (z.limb 2).toBytes) := fun z ↦ by
    rw [List.nil_append, ← List.append_assoc]; rfl
  have e1 : ∀ z : E, z.toBytes = (z.limb 0).toBytes ++ (z.limb 1).toBytes ++ (z.limb 2).toBytes := fun z ↦ rfl
  have e2 : ∀ z : E, z.toBytes = ((z.limb 0).toBytes ++ (z.limb 1).toBytes) ++ (z.limb 2).toBytes ++ [] := fun z ↦ by
    rw [List.append_nil]; rfl
  have h0 := kBytes_unique (bytes_mid (l1 := []) (e0 x ▸ h)) (bytes_mid (l1 := []) (e0 y ▸ h'))
  have h1 := kBytes_unique (a := a + BitVec.ofNat 64 8) (bytes_mid (l1 := (x.limb 0).toBytes) (l2 := (x.limb 2).toBytes) (e1 x ▸ h))
    (bytes_mid (l1 := (y.limb 0).toBytes) (l2 := (y.limb 2).toBytes) (e1 y ▸ h'))
  have h2 := kBytes_unique (a := a + BitVec.ofNat 64 16) (bytes_mid (l1 := (x.limb 0).toBytes ++ (x.limb 1).toBytes) (l2 := []) (e2 x ▸ h))
    (bytes_mid (l1 := (y.limb 0).toBytes ++ (y.limb 1).toBytes) (l2 := []) (e2 y ▸ h'))
  cases x; cases y
  simp only [E.limb] at h0 h1 h2
  exact congr (congr (congrArg _ h0) h1) h2

theorem CellAt.unique {c c' : ProverAsm.Model.Witness.Columns.Cell} (h : CellAt d a c) (h' : CellAt d a c') : c = c' := by
  have h1 := eBytes_unique h.1 h'.1
  have h2 := h.2.unique h'.2
  cases c; cases c'
  exact congr (congrArg _ h1) h2

theorem CellsAt.unique {m m' : ProverAsm.Model.Witness.Columns.Memory} {p p' : Nat → BitVec 64} {b b' : BitVec 64} (h : CellsAt d a m p b) (h' : CellsAt d a m' p' b') : m = m' := by
  obtain ⟨-, h1, h2, -, h3⟩ := h
  obtain ⟨-, h1', h2', -, h3'⟩ := h'
  obtain ⟨rfl, hs⟩ := vec_unique h2 h2'
  have hl := usize_unique h1 h1'
  cases m; cases m'
  obtain rfl := hl
  refine congrArg (ProverAsm.Model.Witness.Columns.Memory.mk · _) (Array.ext hs fun i hi hi' ↦ ?_)
  obtain ⟨g1, g2, -, -, g3⟩ := h3 i hi
  obtain ⟨g1', g2', -, -, g3'⟩ := h3' i hi'
  refine Array.ext (g1.trans g1'.symm) fun j hj hj' ↦ ?_
  have k := g3 j (g1 ▸ hj)
  rw [BitVec.eq_of_toNat_eq (usize_unique g2 g2')] at k
  have k := k.unique (g3' j (g1 ▸ hj))
  simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem hj'] using k

theorem RowsAt.unique {α : Type} {size : Nat} {rowAt : DataMem → BitVec 64 → α → Prop} (hr : ∀ {b r r'}, rowAt d b r → rowAt d b r' → r = r') {rows rows' : Array α}
    (h : RowsAt size rowAt d a rows) (h' : RowsAt size rowAt d a rows') : rows = rows' := by
  obtain ⟨-, h1, cp, _, h2, h3⟩ := h
  obtain ⟨-, h1', cp', _, h2', h3'⟩ := h'
  obtain ⟨rfl, -⟩ := vec_unique h2 h2'
  refine Array.ext (usize_unique h1 h1') fun i hi hi' ↦ ?_
  obtain ⟨-, -, p, _, g1, -, -, g2⟩ := h3 i hi
  obtain ⟨-, -, p', _, g1', -, -, g2'⟩ := h3' i hi'
  obtain ⟨rfl, -⟩ := vec_unique g1 g1'
  exact hr g2 g2'

theorem XrowAt.unique {r r' : ProverAsm.Model.Witness.Tables.Xrow} (h : XrowAt d a r) (h' : XrowAt d a r') : r = r' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h'
  cases r; cases r'
  simp only [ProverAsm.Model.Witness.Tables.Xrow.mk.injEq]
  exact ⟨h1.unique g1, h2.unique g2, h3.unique g3, h4.unique g4, h5.unique g5, h6.unique g6⟩

theorem SrowAt.unique {r r' : ProverAsm.Model.Witness.Tables.Srow} (h : SrowAt d a r) (h' : SrowAt d a r') : r = r' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨g1, g2, g3, g4⟩ := h'
  cases r; cases r'
  simp only [ProverAsm.Model.Witness.Tables.Srow.mk.injEq]
  exact ⟨h1.unique g1, h2.unique g2, h3.unique g3, h4.unique g4⟩

theorem DrowAt.unique {r r' : ProverAsm.Model.Witness.Tables.Drow} (h : DrowAt d a r) (h' : DrowAt d a r') : r = r' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h'
  cases r; cases r'
  simp only [ProverAsm.Model.Witness.Tables.Drow.mk.injEq]
  exact ⟨h1.unique g1, h2.unique g2, h3.unique g3, h4.unique g4, h5.unique g5, h6.unique g6⟩

theorem JrowAt.unique {r r' : ProverAsm.Model.Witness.Tables.Jrow} (h : JrowAt d a r) (h' : JrowAt d a r') : r = r' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := h'
  cases r; cases r'
  simp only [ProverAsm.Model.Witness.Tables.Jrow.mk.injEq]
  exact ⟨h1.unique g1, h2.unique g2, h3.unique g3, h4.unique g4, h5.unique g5, h6.unique g6⟩

theorem KrowAt.unique {r r' : ProverAsm.Model.Witness.Tables.Krow} (h : KrowAt d a r) (h' : KrowAt d a r') : r = r' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h'
  cases r; cases r'
  dsimp only at *
  simp only [ProverAsm.Model.Witness.Tables.Krow.mk.injEq]
  refine ⟨h6.unique g6, h7.unique g7, Array.ext (h3.trans g3.symm) fun j hj hj' ↦ ?_, h8.unique g8, UInt64.toNat_inj.mp (h5.2.symm.trans g5.2),
    Array.ext (h1.trans g1.symm) fun j hj hj' ↦ UInt64.toNat_inj.mp ?_⟩
  · have := (h4 j (h3 ▸ hj)).unique (g4 j (h3 ▸ hj))
    simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem hj'] using this
  · have := (h2 j (h1 ▸ hj)).2.symm.trans (g2 j (h1 ▸ hj)).2
    simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj, Array.getElem?_eq_getElem hj'] using this

theorem Vec32At.unique {p p' : BitVec 64} {n n' : Nat} (h : Vec32At d a p n) (h' : Vec32At d a p' n') : p = p' ∧ n = n' := by
  obtain ⟨_, -, h1, h2, -⟩ := h
  obtain ⟨_, -, h1', h2', -⟩ := h'
  exact ⟨BitVec.eq_of_toNat_eq (usize_unique h1 h1'), usize_unique h2 h2'⟩

theorem TraceAt.unique {t t' : ProverAsm.Model.Witness.Tables.Trace} {b b' : Array Nat} {c c' : Nat} (h : TraceAt d a t b c) (h' : TraceAt d a t' b' c') : t = t' ∧ b = b' ∧ c = c' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, ⟨_, h7, h8⟩, h9⟩ := h
  obtain ⟨g1, g2, g3, g4, g5, g6, ⟨_, g7, g8⟩, g9⟩ := h'
  obtain ⟨rfl, hs⟩ := h7.unique g7
  refine ⟨?_, Array.ext hs fun i hi hi' ↦ (h8 i hi).unique (g8 i hi'), usize_unique h9 g9⟩
  cases t; cases t'
  simp only [ProverAsm.Model.Witness.Tables.Trace.mk.injEq]
  exact ⟨RowsAt.unique XrowAt.unique h1 g1, RowsAt.unique XrowAt.unique h2 g2, RowsAt.unique SrowAt.unique h3 g3, RowsAt.unique DrowAt.unique h4 g4, RowsAt.unique JrowAt.unique h5 g5,
    RowsAt.unique KrowAt.unique h6 g6⟩

theorem boolByte_inj {b b' : Bool} (h : boolByte b = boolByte b') : b = b' := by
  cases b <;> cases b' <;> first | rfl | exact absurd h (by decide)

theorem KeccakFlagsAt.unique {f f' : KeccakFlags} (h : KeccakFlagsAt d a f) (h' : KeccakFlagsAt d a f') : f = f' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨g1, g2⟩ := h'
  have e := bytes_unique h1 g1 rfl
  simp only [List.cons.injEq, and_true] at e
  obtain ⟨e1, e2, e3, e4, e5⟩ := e
  have e6 : f.place = f'.place := by
    cases hp : f.place with
    | none =>
      cases hp' : f'.place with
      | none => rfl
      | some c' =>
        rw [hp] at h2; rw [hp'] at g2
        exact absurd (bytes_unique (l := [0]) (l' := [1, UInt8.ofNat (2 * c'.val)] |>.take 1) h2 (fun i hi ↦ by
          have : i = 0 := by simp at hi; omega
          subst this; exact g2 0 (by simp)) rfl) (by simp)
    | some c =>
      cases hp' : f'.place with
      | none =>
        rw [hp] at h2; rw [hp'] at g2
        exact absurd (bytes_unique (l := [0]) (l' := [1, UInt8.ofNat (2 * c.val)] |>.take 1) g2 (fun i hi ↦ by
          have : i = 0 := by simp at hi; omega
          subst this; exact h2 0 (by simp)) rfl) (by simp)
      | some c' =>
        rw [hp] at h2; rw [hp'] at g2
        have e := bytes_unique h2 g2 rfl
        simp only [List.cons.injEq, and_true, true_and] at e
        have e := congrArg UInt8.toNat e
        simp only [UInt8.toNat_ofNat'] at e
        exact congrArg some (Fin.ext (by omega))
  obtain ⟨⟨_, _, _, _, _, _⟩, _⟩ := f
  obtain ⟨⟨_, _, _, _, _, _⟩, _⟩ := f'
  dsimp only at *
  obtain rfl := boolByte_inj e1
  obtain rfl := boolByte_inj e2
  obtain rfl := boolByte_inj e3
  obtain rfl := boolByte_inj e4
  obtain rfl := boolByte_inj e5
  obtain rfl := e6
  rfl

/-- The byte of an instruction's variant. -/
private def tag : ProverAsm.Model.Witness.Tables.Op → UInt8
  | .xor .. => 0
  | .mul .. => 1
  | .set .. => 2
  | .deref .. => 3
  | .jump .. => 4
  | .keccak .. => 5

private theorem OpAt.tag_at {op : ProverAsm.Model.Witness.Tables.Op} (h : OpAt d a op) : d.get? (a + BitVec.ofNat 64 0) = some (tag op) := by
  obtain ⟨-, -, h⟩ := h
  cases op <;> exact h.1 0 (by simp)

theorem OpAt.unique {op op' : ProverAsm.Model.Witness.Tables.Op} (h : OpAt d a op) (h' : OpAt d a op') : op = op' := by
  have ht := Option.some.inj (h.tag_at.symm.trans h'.tag_at)
  obtain ⟨-, -, h⟩ := h
  obtain ⟨-, -, h'⟩ := h'
  cases op <;> cases op' <;> try (exfalso; revert ht; simp [tag]; done)
  · rw [h.2.1.unique h'.2.1, h.2.2.1.unique h'.2.2.1, h.2.2.2.unique h'.2.2.2]
  · rw [h.2.1.unique h'.2.1, h.2.2.1.unique h'.2.2.1, h.2.2.2.unique h'.2.2.2]
  · rw [h.2.1.unique h'.2.1, eBytes_unique h.2.2 h'.2.2]
  · rename_i _ _ _ m _ _ _ m'
    have hm : m = m' := by
      have e := bytes_unique h.1 h'.1 rfl
      simp only [List.cons.injEq, and_true, true_and] at e
      cases m <;> cases m' <;> first | rfl | exact absurd e (by decide)
    rw [h.2.1.unique h'.2.1, h.2.2.1.unique h'.2.2.1, h.2.2.2.unique h'.2.2.2, hm]
  · rw [h.2.1.unique h'.2.1, h.2.2.1.unique h'.2.2.1, h.2.2.2.unique h'.2.2.2]
  · obtain ⟨-, h1, h2, h3, h4, h5, h6, h7⟩ := h
    obtain ⟨-, g1, g2, g3, g4, g5, g6, g7⟩ := h'
    rw [h1.unique g1, funext fun j ↦ (h2 j).unique (g2 j), h3.unique g3, h4.unique g4, h5.unique g5, h6.unique g6, funext fun j ↦ (h7 j).unique (g7 j)]

theorem ProgAt.unique {p p' : Array ProverAsm.Model.Witness.Tables.Op} (h : ProgAt d a p) (h' : ProgAt d a p') : p = p' := by
  obtain ⟨_, h1, h2⟩ := h
  obtain ⟨_, g1, g2⟩ := h'
  obtain ⟨rfl, hs⟩ := vec_unique h1 g1
  exact Array.ext hs fun i hi hi' ↦ (h2 i hi).unique (g2 i hi')

theorem BlocksAt.unique {b b' : BitVec 64} {l l' : Array KeccakState} (h : BlocksAt d a b l) (h' : BlocksAt d a b' l') : l = l' := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨g1, g2⟩ := h'
  obtain ⟨rfl, hs⟩ := vec_unique h1 g1
  refine Array.ext hs fun i hi hi' ↦ ?_
  exact Vector.ext fun j hj ↦ UInt64.toNat_inj.mp ((h2 i hi j hj).2.symm.trans (g2 i hi' j hj).2)

/-- **The memory determines the execution, the program and the steps** of the build's arguments. -/
theorem BuildArgs.At.fields {x y : BuildArgs} {loc : BuildLoc} {m : MachineData} (h : x.At loc m d) (h' : y.At loc m d) : SameFields x y := by
  obtain ⟨⟨h1, -, -, -, -, h2, h3, h4⟩, h5, h6, -⟩ := h
  obtain ⟨⟨g1, -, -, -, -, g2, g3, g4⟩, g5, g6, -⟩ := h'
  obtain ⟨t1, t2, t3⟩ := h2.unique g2
  exact ⟨h1.unique g1, t1, t2, t3, usize_unique h3 g3, usize_unique h4 g4, h5.unique g5, h6.unique g6⟩

end

end ProverAsm.Contract.Layout

#guard_axioms ProverAsm.Contract.Layout.BuildArgs.At.fields
