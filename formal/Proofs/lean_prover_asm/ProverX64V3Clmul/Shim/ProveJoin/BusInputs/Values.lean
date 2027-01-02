import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.Columns
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.WholeTarget
import ProverAsm.Heavy

/-!
# The arrays that the stretch makes are the arguments of `prove_balance`

`owners_eq`: the owners of the layout's blocks are those of the sources in `Lists.lean`. `owners_at`, `spans_at`, `cols_at`: the three owners' `Vec`s, the spans and the slices, as `BalanceArgs.InputsAt` has them.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Model.Bus.Balance
open ProverX64V3Clmul.Shim.ProveJoin.BusTables ProverAsm.Contract.Bus.Balance
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (Placement BusBlock busBlocks tables globalColumnBases)

/-- The owner of a source. -/
def ownVal (v : Nat) : Option (Nat × Nat) := if v < 2 then none else some (v - 2, bases.getD (v - 2) 0)

private theorem owner_rows {β : Type} (g : LeanVM.Protocol.Verifier.Table → List β) (f : LeanVM.Protocol.Verifier.Table → Nat → Nat → β → BusBlock) (hf : ∀ t h n c, (f t h n c).owner = t.opcode) {hs rs : List Nat} (h1 : hs.length = 6) (h2 : rs.length = 6) :
    ((List.zip tables (List.zip hs rs)).flatMap fun x ↦ (g x.1).map (f x.1 x.2.1 x.2.2)).map (·.owner) = tables.flatMap fun t ↦ List.replicate (g t).length t.opcode := by
  have h : (List.zip tables (List.zip hs rs)).map Prod.fst = tables := List.map_fst_zip (by rw [List.length_zip, h1, h2]; decide)
  conv_rhs => rw [← h]
  rw [List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun x _ ↦ ?_
  rw [List.map_map, List.eq_replicate_iff]
  exact ⟨List.length_map _, fun o ho ↦ by obtain ⟨c, -, rfl⟩ := List.mem_map.mp ho; exact hf _ _ _ _⟩

private theorem owner_lists : (List.replicate 3 none ++ (tables.flatMap fun t ↦ List.replicate t.flushes.push.length t.opcode).map fun o ↦ some (o, globalColumnBases.getD o 0)) = srcB.map ownVal ∧
    (List.replicate 3 none ++ (tables.flatMap fun t ↦ List.replicate t.flushes.pull.length t.opcode).map fun o ↦ some (o, globalColumnBases.getD o 0)) = srcB.map ownVal ∧
    (List.replicate 0 none ++ (tables.flatMap fun t ↦ List.replicate t.countColumns.length t.opcode).map fun o ↦ some (o, globalColumnBases.getD o 0)) = srcC.map ownVal := by decide +kernel

section
variable {prog : LeanIsaProgram} {input : PublicInput} {e : LeanVM.Semantics.Execution prog} {W : Witness}

/-- **The owners of an honest layout's blocks.** -/
theorem owners_eq (hW : witness? prog input e = some W) : ownersOfLayout W.layout = [srcB.map ownVal, srcB.map ownVal, srcC.map ownVal] := by
  obtain ⟨h1, h2, h3, -⟩ := honest_layout hW
  obtain ⟨o1, o2, o3⟩ := owner_lists
  have e1 : W.layout.push = _ := (congrArg Prod.fst h3).symm
  have e2 : W.layout.pull = _ := (congrArg (·.2.1) h3).symm
  have e3 : W.layout.count = _ := (congrArg (·.2.2) h3).symm
  have m : ∀ (n : Nat) (l : List BusBlock), ownersOf n l = List.replicate n none ++ (l.map (·.owner)).map fun o ↦ some (o, globalColumnBases.getD o 0) := fun n l ↦ by
    unfold ownersOf
    rw [List.map_map]
    rfl
  have p1 : ownersOf 3 W.layout.push = srcB.map ownVal := by
    rw [m, ← o1]
    exact congrArg (fun l ↦ _ ++ List.map _ l) ((congrArg (List.map (·.owner)) e1).trans (owner_rows (fun t ↦ t.flushes.push) (fun t h n c ↦ ⟨h, n, c, t.opcode⟩) (fun _ _ _ _ ↦ rfl) h1 h2))
  have p2 : ownersOf 3 W.layout.pull = srcB.map ownVal := by
    rw [m, ← o2]
    exact congrArg (fun l ↦ _ ++ List.map _ l) ((congrArg (List.map (·.owner)) e2).trans (owner_rows (fun t ↦ t.flushes.pull) (fun t h n c ↦ ⟨h, n, c, t.opcode⟩) (fun _ _ _ _ ↦ rfl) h1 h2))
  have p3 : ownersOf 0 W.layout.count = srcC.map ownVal := by
    rw [m, ← o3]
    exact congrArg (fun l ↦ _ ++ List.map _ l) ((congrArg (List.map (·.owner)) e3).trans (owner_rows (fun t ↦ t.countColumns) (fun t h n l ↦ ⟨h, n, [LeanVM.Protocol.Verifier.Form.col l], t.opcode⟩) (fun _ _ _ _ ↦ rfl) h1 h2))
  unfold ownersOfLayout
  rw [p1, p2, p3]

/-- The sides have 59, 59 and 49 blocks. -/
theorem sides_length (hW : witness? prog input e = some W) : (sidesOf W.layout).1.length = 59 ∧ (sidesOf W.layout).2.1.length = 59 ∧ (sidesOf W.layout).2.2.length = 49 := by
  have h := owners_eq hW
  unfold ownersOfLayout at h
  obtain ⟨h1, h⟩ := List.cons.inj h
  obtain ⟨h2, h⟩ := List.cons.inj h
  obtain ⟨h3, -⟩ := List.cons.inj h
  have l1 := congrArg List.length h1
  have l2 := congrArg List.length h2
  have l3 := congrArg List.length h3
  unfold ownersOf at l1 l2 l3
  simp only [List.length_append, List.length_replicate, List.length_map, src_lengths.1, src_lengths.2] at l1 l2 l3
  unfold sidesOf
  refine ⟨?_, ?_, ?_⟩
  · show (_ ++ _ : List Block).length = _
    rw [List.length_append, List.length_map, show (frameworkPush W.layout.logMemory W.layout.logBytecode).length = 3 from rfl]; exact l1
  · show (_ ++ _ : List Block).length = _
    rw [List.length_append, List.length_map, show (frameworkPull W.layout.logMemory W.layout.logBytecode).length = 3 from rfl]; exact l2
  · show (List.map tableBlock _).length = _
    rw [List.length_map]; omega

private theorem us {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) (hv : v < 2 ^ 64) : UsizeAt d a v := ProverAsm.Bus.X64.usizeAt_of_wordAt h hv

theorem ownVal_at {d : DataMem} {a : BitVec 64} {v : Nat} (h : OwnAt d a v) (hv : v < 8) : OptPairAt d a (ownVal v) := by
  unfold ownVal
  obtain ⟨h1, h2⟩ := h
  have hb : ∀ v < 8, bases.getD (v - 2) 0 < 2 ^ 64 := by decide
  split_ifs at h1 ⊢ with h0
  · exact us h1 (by decide)
  · obtain ⟨h3, h4⟩ := h2 (by omega)
    exact ⟨us h1 (by decide), us h3 (by omega), us h4 (hb v hv)⟩

/-- **The three owners' `Vec`s.** -/
theorem owners_at (hW : witness? prog input e = some W) {d : DataMem} {a q0 q1 q2 : BitVec 64} (hx : ∀ {o v x : Nat}, (o, v) ∈ vecs1264 q0 q1 q2 → o = 1264 + x → WordAt d (a + BitVec.ofNat 64 x) 8 v) (h0 : q0 ≠ 0 ∧ q1 ≠ 0 ∧ q2 ≠ 0) (h8 : q0.toNat % 8 = 0 ∧ q1.toNat % 8 = 0 ∧ q2.toNat % 8 = 0)
    (o0 : OwnL d q0 0 59) (o1 : OwnL d q1 59 59) (o2 : OwnL d q2 118 49) : OwnersAt d a (ownersOfLayout W.layout) := by
  rw [owners_eq hW]
  obtain ⟨l1, l2⟩ := src_lengths
  have sm := srcAll_small
  obtain ⟨-, sb, sc⟩ := srcAll_at
  have oo : ∀ x y, off (off a x) y = a + BitVec.ofNat 64 (x + y) := fun x y ↦ by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have V : ∀ (s : Nat) (p : BitVec 64) (n : Nat), n < 2 ^ 63 → p ≠ 0 → p.toNat % 8 = 0 → WordAt d (a + BitVec.ofNat 64 (24 * s)) 8 n → WordAt d (a + BitVec.ofNat 64 (24 * s + 8)) 8 p.toNat → WordAt d (a + BitVec.ofNat 64 (24 * s + 16)) 8 n → VecAt d (off a (24 * s)) p n := fun s p n hn h0 h8 w0 w1 w2 ↦
    ⟨n, us w0 (by omega), by rw [oo]; exact us w1 p.isLt, by rw [oo]; exact us w2 (by omega), le_rfl, hn, h0, h8⟩
  have G : ∀ (src : List Nat) (p : BitVec 64) (o : Nat), (∀ j < src.length, srcAll.getD (o + j) 0 = src.getD j 0) → o + src.length ≤ 167 → OwnL d p o src.length → ∀ b (hb : b < (src.map ownVal).length), OptPairAt d (off p (24 * b)) (src.map ownVal)[b] := fun src p o he hl ho b hb ↦ by
    rw [List.length_map] at hb
    have h1 := ho b hb
    have h2 := he b hb
    have h3 := sm (o + b) (by omega)
    rw [h2] at h1 h3
    rw [List.getElem_map]
    have e1 : src.getD b 0 = src[b] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, Option.getD_some]
    rw [e1] at h1 h3
    exact ownVal_at h1 h3
  refine ⟨rfl, fun s hs ↦ ?_⟩
  obtain rfl | rfl | rfl : s = 0 ∨ s = 1 ∨ s = 2 := by omega
  · refine ⟨q0, ?_, G srcB q0 0 (fun j hj ↦ by rw [Nat.zero_add]; exact (sb j (l1 ▸ hj)).1) (by omega) (by rw [l1]; exact o0)⟩
    show VecAt d _ _ (srcB.map ownVal).length
    rw [List.length_map, l1]
    exact V 0 q0 59 (by decide) h0.1 h8.1 (hx (o := 1264) (v := 59) (by simp) (by decide)) (hx (o := 1272) (v := q0.toNat) (by simp) (by decide)) (hx (o := 1280) (v := 59) (by simp) (by decide))
  · refine ⟨q1, ?_, G srcB q1 59 (fun j hj ↦ (sb j (l1 ▸ hj)).2) (by omega) (by rw [l1]; exact o1)⟩
    show VecAt d _ _ (srcB.map ownVal).length
    rw [List.length_map, l1]
    exact V 1 q1 59 (by decide) h0.2.1 h8.2.1 (hx (o := 1288) (v := 59) (by simp) (by decide)) (hx (o := 1296) (v := q1.toNat) (by simp) (by decide)) (hx (o := 1304) (v := 59) (by simp) (by decide))
  · refine ⟨q2, ?_, G srcC q2 118 (fun j hj ↦ sc j (l2 ▸ hj)) (by omega) (by rw [l2]; exact o2)⟩
    show VecAt d _ _ (srcC.map ownVal).length
    rw [List.length_map, l2]
    exact V 2 q2 49 (by decide) h0.2.2 h8.2.2 (hx (o := 1312) (v := 49) (by simp) (by decide)) (hx (o := 1320) (v := q2.toNat) (by simp) (by decide)) (hx (o := 1328) (v := 49) (by simp) (by decide))

end

/-- **The tables' spans.** -/
theorem spans_at {d : DataMem} {p : BitVec 64} (h : SpanTo d p 12) : ProverAsm.Contract.Bus.Balance.PairsAt d p tableSpans := fun i hi ↦ by
  have hl : tableSpans.length = 6 := rfl
  have hv : ∀ i (h : i < tableSpans.length), (tableSpans[i].1 = spanV.getD (2 * i) 0 ∧ tableSpans[i].2 = spanV.getD (2 * i + 1) 0) ∧ spanV.getD (2 * i) 0 < 2 ^ 64 ∧ spanV.getD (2 * i + 1) 0 < 2 ^ 64 := by decide +kernel
  obtain ⟨⟨e1, e2⟩, b1, b2⟩ := hv i hi
  rw [e1, e2]
  refine ⟨us ?_ b1, us ?_ b2⟩
  · have := h (2 * i) (by omega)
    rwa [show 8 * (2 * i) = 16 * i by omega] at this
  · have := h (2 * i + 1) (by omega)
    rwa [show 8 * (2 * i + 1) = 16 * i + 8 by omega] at this

/-- **The slices of the columns.** -/
theorem cols_at {d : DataMem} {sl : BitVec 64} {V : Nat → BitVec 64 × Nat} {cols : List (List K)} (h : SliceL d sl V 210) (hw : sl.toNat + 3360 ≤ 2 ^ 64) (hl : cols.length = 210)
    (hc : ∀ i < 210, (V i).2 = (cols.getD i []).length ∧ (V i).1 ≠ 0 ∧ (V i).1.toNat % 8 = 0 ∧ KsAt d (V i).1 (cols.getD i [])) : ColsAt d sl ((List.range 210).map fun i ↦ (V i).1) cols := by
  refine ⟨by unfold NoWrap; omega, by rw [List.length_map, List.length_range, hl], fun i hi ↦ ?_⟩
  have hi' : i < 210 := hl ▸ hi
  obtain ⟨h1, h2, h3, h4⟩ := hc i hi'
  obtain ⟨w1, w2⟩ := h i hi'
  have e1 : ((List.range 210).map fun i ↦ (V i).1).getD i 0 = (V i).1 := getD_range _ hi'
  have e2 : cols.getD i [] = cols[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [e1, ← e2]
  refine ⟨us w1 (V i).1.isLt, ?_, h2, h3, h4⟩
  rw [← h1]
  refine us w2 ?_
  have := h4.1
  unfold NoWrap at this
  omega

#guard_axioms owners_eq
#guard_axioms owners_at
#guard_axioms spans_at
#guard_axioms cols_at

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
