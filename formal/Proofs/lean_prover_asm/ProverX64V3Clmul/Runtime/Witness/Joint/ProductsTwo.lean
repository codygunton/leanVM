module

public import ProverX64V3Clmul.Runtime.Witness.Joint.Grown
public import ProverAsm.Contract.Bus.Rows.Products
public import ProverAsm.Witness.OodTwo
public import ProverAsm.Witness.BusEntry
import ProverAsm.Contract.Prove.LateImage
import ProverAsm.Witness.ColdLibFacts
import ProverAsm.Model.OrchA.BusFollows.Gkr
import ProverAsm.Heavy

/-!
# A state with two threads that meets every premise of the rows on `gkr::prove_products_with` (x86-64)

`products_met`: one host, the model library, a pool of two threads and one call meet together all premises of the rows C8.04 (`RoundLoopHead`) and C8.05 (`ProductsReturn`), with no premise left: `BusCalls`, the
placed code, the bounds of the stack, `ProductsCall` with each of its clauses, and the row's condition on the depth and the round. `round_loop_head_met` has the condition of C8.04 for each step `j` from `1` to
`6` and each round of it, `products_return_met` that of C8.05. `ProductsMet.run`: so each row speaks of a run from this state.

- The three trees have depth `14`, so the last steps' layers have `2 ^ 10` rows and more, and the code dispatches them. Push and pull have the same leaves, the count tree others. Of each tree `16000` leaves are
  stored, none of them `1`. The rest is a run of ones.
- The products of four and of sixteen are the specification's layers (`treeLayers`). No check evaluates a leaf or a layer.
- The leaves' buffers and the proof's are blocks of the model library (`Grown.lean`), so the function can free them. The proof has 32 bytes already.
- The host is the model of a process with two threads, where the one library is code (`Grown.lean`): the second thread and a ready pool of `T = 2` are in the runtime's state, and that thread has not started.

**What it does not show**: that a run of the prover comes to this state. The state is built, not reached, and the trees are none of an execution's.
-/

namespace ProverAsm.Witness.ProductsTwo

open NativeRustcX64 LeanVM.Parameters LeanVM.Prover ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Stages
open ProverAsm.Witness.Commit (Ent LayOk w)
open ProverAsm.Witness.BusEntry (hdr lvBytes leavesAt_of holdsAt_append length_w length_hdr usizeAt_slice)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.TwoState (spongeZ state_zero)
open ProverAsm.Witness.Grown
open ProverAsm.Witness.States (holeLib holeOff_lib busCalls_two)
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)
open XmssAsm.Witness (HoldsAt)

@[expose] public section

/-! ## The trees -/

/-- Leaf `i` of the push and the pull tree (`k = 0`), of the count tree (`k = 1`). -/
def leafE (k i : Nat) : E := if i < 16000 then ⟨⟨UInt64.ofNat (i + 2 + k)⟩, 0, 0⟩ else 1

/-- The leaves. -/
@[irreducible] def leavesE (k : Nat) : Array E := ((List.range 16384).map (leafE k)).toArray

/-- The stored leaves. -/
@[irreducible] def valuesE (k : Nat) : List E := (List.range 16000).map (leafE k)

/-- The layer `j` levels up. -/
@[irreducible] def layerE (k j : Nat) : List E := ((treeLayers 14 (leavesE k)).getD j #[]).toList

/-- What a `Leaves` holds. -/
def vecsE (k : Nat) : LeafVecs := ⟨valuesE k, layerE k 2, layerE k 4, [(16000, 16384)]⟩

/-! ## The blocks and the bytes -/

/-- The blocks' sizes: the proof's; for each tree the leaves, the products of four and of sixteen, the runs. -/
def sizesP : List Nat := [64, 393216, 98304, 24576, 32, 393216, 98304, 24576, 32, 393216, 98304, 24576, 32]

/-- Where the library puts them. -/
def blocksP : List (BitVec 64 × Nat) := [(0x10100760#64, 64),
  (0x101007b0#64, 393216), (0x101607c0#64, 98304), (0x101787d0#64, 24576), (0x1017e7e0#64, 32),
  (0x1017e810#64, 393216), (0x101de820#64, 98304), (0x101f6830#64, 24576), (0x101fc840#64, 32),
  (0x101fc870#64, 393216), (0x1025c880#64, 98304), (0x10274890#64, 24576), (0x1027a8a0#64, 32)]

/-- Tree `t`'s buffers. -/
def bufsP (t : Nat) : LeavesBufs :=
  ⟨(BitVec.ofNat 64 (0x101007b0 + 0x7e060 * t), 16384), (BitVec.ofNat 64 (0x101607c0 + 0x7e060 * t), 4096), (BitVec.ofNat 64 (0x101787d0 + 0x7e060 * t), 1024),
    (BitVec.ofNat 64 (0x1017e7e0 + 0x7e060 * t), 2)⟩

/-- Tree `t`'s bytes: its `Leaves`, the leaves, the products of four and of sixteen, the run. -/
def treeEnts (t : Nat) : List Ent := [
  (BitVec.ofNat 64 (0x202000 + 96 * t), 96, lvBytes (bufsP t) (vecsE (t / 2))), ((bufsP t).values.1, 384000, (valuesE (t / 2)).flatMap E.toBytes),
  ((bufsP t).fours.1, 98304, (layerE (t / 2) 2).flatMap E.toBytes), ((bufsP t).sixteens.1, 24576, (layerE (t / 2) 4).flatMap E.toBytes),
  ((bufsP t).ones.1, 16, w 16000 ++ w 16384)]

/-- The `ProverState`'s heap: a proof with a block of 64 bytes, no openings. -/
def heapP : TranscriptTier.PsHeap := ⟨⟨64, 0x10100760⟩, ⟨0, 8⟩, []⟩

/-- All bytes: the `ProverState`, the proof, the trees'. -/
def entsP : List Ent := [(0x203000#64, 240, List.replicate 240 0), (0x2030F0#64, 24, hdr 64 0x10100760 32), (0x203108#64, 24, hdr 0 8 0), (0x10100760#64, 32, List.replicate 32 7)] ++
  (treeEnts 0 ++ treeEnts 1 ++ treeEnts 2)

/-- The places of the bytes. -/
def placesP : List (BitVec 64 × Nat) := [(0x203000#64, 240), (0x2030F0#64, 24), (0x203108#64, 24), (0x10100760#64, 32),
  (0x202000#64, 96), (0x101007b0#64, 384000), (0x101607c0#64, 98304), (0x101787d0#64, 24576), (0x1017e7e0#64, 16),
  (0x202060#64, 96), (0x1017e810#64, 384000), (0x101de820#64, 98304), (0x101f6830#64, 24576), (0x101fc840#64, 16),
  (0x2020C0#64, 96), (0x101fc870#64, 384000), (0x1025c880#64, 98304), (0x10274890#64, 24576), (0x1027a8a0#64, 16)]

/-- **The arguments.** -/
def argsP : ProductsArgs :=
  ⟨14, fun t ↦ leavesE (t.val / 2), fun t ↦ vecsE (t.val / 2), fun t ↦ bufsP t.val, ⟨spongeZ, List.replicate 32 7, [], heapP⟩⟩

/-- The arguments' regions: the result, the `Leaves`, the `ProverState`, the blocks. -/
def regionsP : List (BitVec 64 × Nat) := [(0x201000#64, 96), (0x202000#64, 288), (0x203000#64, 288)] ++ blocksP

/-- **The entry.** -/
def entryP (d : DataMem) : MachineData where
  regs := { rsp := 0x800008, rdi := 0x201000, rsi := 0x202000, rdx := 0x203000 }
  dmem := mem d entsP

/-- **All premises of a row of `prove_products_with` hold together** at one host, one library, one pool of two threads or more with its second worker there, and one call of a tree of depth 14: those of
`FromProducts`, whose condition on the arguments is `need`. The library owns the hole besides (`HoleOff`), which the row does not ask. -/
def ProductsMet (need : ProductsArgs → Prop) : Prop :=
  ∃ (_ : Host) (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS k S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData),
    (2 ≤ T ∧ σ.tls 1 ≠ 0 ∧ PoolReady σ T pool wp cell sc m0.dmem ∧ g.D = 14) ∧ HoleOff rt ∧ BusCalls rt S0 Sw tb cell offS ∧ Placed productsCode k ∧ busStack S0 ≤ S + 2464 ∧ rt.budget = S0 ∧ sc.off = offS ∧ need g ∧
      ProductsCall rt S σ T pool wp tb cell sc g m0

end

public section

/-! ## The trees -/

theorem size_leaves (k : Nat) : (leavesE k).size = 2 ^ 14 := by
  unfold leavesE
  rw [List.size_toArray, List.length_map, List.length_range]
  rfl

theorem length_values (k : Nat) : (valuesE k).length = 16000 := by
  unfold valuesE
  rw [List.length_map, List.length_range]

theorem size_layer (k : Nat) {j : Nat} (hj : j ≤ 14) : ((treeLayers 14 (leavesE k)).getD j #[]).size = 2 ^ (14 - j) :=
  ProverAsm.Model.OrchA.BusFollows.size_treeLayers_pow (size_leaves k) hj

theorem length_layer (k : Nat) {j : Nat} (hj : j ≤ 14) : (layerE k j).length = 2 ^ (14 - j) := by
  unfold layerE
  rw [Array.length_toList, size_layer k hj]

theorem leaf_get (k : Nat) {i : Nat} (hi : i < 16384) (x : E) : (leavesE k).getD i x = leafE k i := by
  unfold leavesE
  simp [Array.getD_eq_getD_getElem?, hi]

theorem stores_all {T : Array E} (h : 0 < T.size) : StoresLevel T.toList T :=
  ⟨by rwa [Array.length_toList], by rw [Array.length_toList], fun i hi ↦ by simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, hi]⟩

/-- **The `Leaves` holds its tree.** -/
theorem vecs_of (k : Nat) : LeavesOf (leavesE k) 14 (vecsE k) := by
  have full : ∀ j ≤ 14, StoresLevel (layerE k j) ((treeLayers 14 (leavesE k)).getD j #[]) := fun j hj ↦ by
    unfold layerE
    exact stores_all (by rw [size_layer k hj]; exact Nat.two_pow_pos _)
  refine ⟨size_leaves k, ⟨?_, ?_, fun i hi ↦ ?_⟩, fun _ ↦ full 2 (by decide), fun _ ↦ full 4 (by decide), List.pairwise_singleton _ _, fun r hr ↦ ?_⟩
  · show 0 < (valuesE k).length
    rw [length_values]
    decide
  · show (valuesE k).length ≤ _
    rw [length_values, size_leaves]
    decide
  · rw [size_leaves] at hi
    rw [leaf_get k (by omega)]
    show _ = (valuesE k).getD i 1
    unfold valuesE
    by_cases h : i < 16000
    · simp [List.getD_eq_getElem?_getD, h]
    · simp [List.getD_eq_getElem?_getD, h, leafE]
  · obtain rfl := List.mem_singleton.1 hr
    refine ⟨by decide, fun p h1 h2 ↦ ?_⟩
    have h1 : 16000 ≤ p := h1
    have h2 : p < 16384 := h2
    rw [leaf_get k h2, leafE, ite_eq_right (by omega)]

/-! ## The bytes -/

theorem blocks_eq : blocksAt 0x10100750 sizesP = blocksP := by decide

theorem places_eq : entsP.map (fun e ↦ (e.1, e.2.1)) = placesP := rfl

theorem length_es (xs : List E) : (xs.flatMap E.toBytes).length = 24 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, NativeProver.Transcript.length_toBytes, List.length_cons]
    show 24 + _ = _
    omega

theorem tree_len (t : Nat) : ∀ e ∈ treeEnts t, e.2.2.length = e.2.1 := by
  simp only [treeEnts, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨by simp only [lvBytes, List.length_append, length_hdr], ?_, ?_, ?_, by simp only [List.length_append, length_w]⟩
  · rw [length_es, length_values]
  · rw [length_es, length_layer _ (by decide)]
    rfl
  · rw [length_es, length_layer _ (by decide)]
    rfl

theorem head_len : ∀ e ∈ ([(0x203000#64, 240, List.replicate 240 0), (0x2030F0#64, 24, hdr 64 0x10100760 32), (0x203108#64, 24, hdr 0 8 0), (0x10100760#64, 32, List.replicate 32 7)] : List Ent),
    e.2.2.length = e.2.1 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  exact ⟨List.length_replicate .., length_hdr .., length_hdr .., List.length_replicate ..⟩

theorem args_ok : Args sizesP entsP where
  pos := by decide
  room := by decide
  len e he := by
    rcases List.mem_append.1 he with he | he
    · exact head_len e he
    · rcases List.mem_append.1 he with he | he
      · exact (List.mem_append.1 he).elim (tree_len 0 e) (tree_len 1 e)
      · exact tree_len 2 e he
  lay := by
    rw [places_eq]
    decide
  place e he := by
    have h : ∀ r ∈ placesP, (0x100000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x400000) ∨ ∃ b ∈ blocksP, r.1 = b.1 ∧ r.2 ≤ b.2 := by decide
    rw [blocks_eq]
    exact h (e.1, e.2.1) (places_eq ▸ List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he)

theorem region_arg : ∀ r ∈ regionsP, Arg sizesP r := by
  unfold Arg
  rw [blocks_eq]
  decide

theorem region_apart : regionsP.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  unfold Apart
  decide

theorem regions_eq (d : DataMem) : argsP.regions (entryP d) = regionsP := rfl

theorem taken_sub : ∀ b ∈ argsP.taken, b ∈ blocksP := by
  rw [show argsP.taken = blocksP.tail from rfl]
  exact fun b ↦ List.mem_of_mem_tail

/-! ## What the image has -/

theorem tables_in : ∀ t ∈ productsRodata, t ∈ proveImageAll.tables ∧ 0 < t.2.length := by decide +kernel

theorem slots_in : ∀ v ∈ gkrVtables ++ fillEqVtables, (v.1, vtableCall, v.2) ∈ proveImageAll.slots ∧ (v.1, vtableCall + 8) ∈ proveImageAll.reads := by decide +kernel

theorem rc_in : (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) ∈ proveImageAll.tables := TwoState.rc_table

section
variable [Kraken.Labels]

theorem fix_tables : ∀ r ∈ tableRegions productsRodata, Fix r := fun r hr ↦ by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hr
  exact ⟨(tables_in t ht).2, table_fixed (tables_in t ht).1⟩

theorem fix_vtables : ∀ r ∈ vtableRegions (dispatchVtables (gkrVtables ++ fillEqVtables)), Fix r := fun r hr ↦ by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hp
  exact ⟨Nat.succ_pos _, read_fixed (l := (v.1, vtableCall + 8)) (slots_in v hv).2⟩

theorem fix_rc : Fix (TranscriptTier.rcAddr, TranscriptTier.rcSize) := ⟨show 0 < 192 by decide, table_fixed rc_in⟩

theorem fix_index {l : Label} (hl : l ∈ proveImageAll.tls) : ∀ r ∈ tlsIndexRegions [addrOf l], Fix r := fun r hr ↦ by
  obtain rfl := List.mem_singleton.1 hr
  exact ⟨Nat.succ_pos _, tls_fixed hl⟩

end

/-! ## The entry -/

section
variable [Host] [End] {G C : Label → Nat} {S : Nat} {σ : RtState} {d : DataMem}

theorem at_entry (hF : HostFacts G C) (hT : ThreadFacts C) (H : Heap G C σ d sizesP) (hS : S ≤ 0x400000) : At G C S σ d sizesP entsP (entryP d) :=
  ⟨hF, hT, args_ok, H, rfl, rfl, hS⟩

variable (h : At G C S σ d sizesP entsP (entryP d))
include h

theorem ent (i : Nat) {e : Ent} (he : entsP[i]? = some e) : HoldsAt (entryP d).dmem e.1 e.2.2 := h.holds (List.mem_of_getElem? he)

omit [Host] [End] h in
/-- The three words of a `Vec`'s header. -/
theorem words3 {d : DataMem} {a p : BitVec 64} {c l : Nat} (hh : HoldsAt d a (hdr c p l)) (hc : c < 2 ^ 64) (hl : l < 2 ^ 64) :
    ProverAsm.Runtime.WordAt d a 8 c ∧ ProverAsm.Runtime.WordAt d (a + 8#64) 8 p.toNat ∧ ProverAsm.Runtime.WordAt d (a + 16#64) 8 l := by
  obtain ⟨h12, h3⟩ := holdsAt_append hh
  obtain ⟨h1, h2⟩ := holdsAt_append h12
  simp only [List.length_append, length_w] at h2 h3
  have e : ∀ {n : Nat}, n < 2 ^ 64 → n.toUInt64.toNat = n := fun hn ↦ UInt64.toNat_ofNat_of_lt' hn
  have w1 := ProverAsm.Witness.TranscriptTier.wordAt8 h1
  have w2 := ProverAsm.Witness.TranscriptTier.wordAt8 h2
  have w3 := ProverAsm.Witness.TranscriptTier.wordAt8 h3
  rw [e hc] at w1
  rw [e p.isLt] at w2
  rw [e hl] at w3
  exact ⟨w1, w2, w3⟩

/-- **The transcript**: the `ProverState`, its proof and its block. -/
theorem ps_entry : PsPre (held σ) 0x203000#64 argsP.ps (entryP d).dmem := by
  have h1 := ent h 0 (e := (0x203000#64, 240, List.replicate 240 0)) rfl
  have h2 := words3 (ent h 1 (e := (0x2030F0#64, 24, hdr 64 0x10100760 32)) rfl) (by decide) (by decide)
  have h3 := words3 (ent h 2 (e := (0x203108#64, 24, hdr 0 8 0)) rfl) (by decide) (by decide)
  have h4 := ent h 3 (e := (0x10100760#64, 32, List.replicate 32 7)) rfl
  refine ⟨⟨⟨_, state_zero, h1⟩, ⟨⟨h2.1, h2.2.1, h2.2.2, show 32 ≤ 64 by decide⟩, fun b hb ↦ ?_, h4⟩, ⟨h3.1, h3.2.1, h3.2.2, Nat.le_refl _⟩,
    fun b hb ↦ absurd hb List.not_mem_nil, rfl, fun i hi ↦ absurd hi (Nat.not_lt_zero i), ⟨?_, ?_⟩⟩, rfl, (h.file.table _ rc_in).1⟩
  · have hb : b ∈ [((0x10100760#64, 64) : BitVec 64 × Nat)] := hb
    obtain rfl := List.mem_singleton.1 hb
    have hl : ((0x10100760#64, 64) : BitVec 64 × Nat) ∈ (held σ).live := (h.heap.live _).2 (.inl (by rw [blocks_eq]; exact List.mem_cons_self))
    exact ⟨hl, (h.live.2.2 _ hl).1, by unfold NoWrap; decide⟩
  · show ∀ r ∈ [((0x203000#64, 288) : BitVec 64 × Nat), (0x10100760#64, 64)], NoWrap r.1 r.2
    unfold NoWrap
    decide
  · show [((0x203000#64, 288) : BitVec 64 × Nat), (0x10100760#64, 64)].Pairwise _
    unfold Apart
    decide

/-- Tree `t`'s `Leaves`. -/
theorem leaves_entry (t : Nat) (ht : t < 3) : LeavesAt (entryP d).dmem (off 0x202000#64 (leavesBytes * t)) (bufsP t) (vecsE (t / 2)) := by
  have hm : ∀ e ∈ treeEnts t, HoldsAt (entryP d).dmem e.1 e.2.2 := fun e he ↦ h.holds (List.mem_append_right _ (by
    obtain rfl | rfl | rfl : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    · exact List.mem_append_left _ (List.mem_append_left _ he)
    · exact List.mem_append_left _ (List.mem_append_right _ he)
    · exact List.mem_append_right _ he))
  have get : ∀ (i : Nat) {e : Ent}, (treeEnts t)[i]? = some e → HoldsAt (entryP d).dmem e.1 e.2.2 := fun i e he ↦ hm e (List.mem_of_getElem? he)
  have a0 : off 0x202000#64 (leavesBytes * t) = BitVec.ofNat 64 (0x202000 + 96 * t) := (BitVec.ofNat_add _ _).symm
  have ok : ∀ t < 3, (16384 < 2 ^ 63 ∧ (bufsP t).values.1 ≠ 0 ∧ (bufsP t).values.1.toNat % 8 = 0) ∧ (4096 < 2 ^ 63 ∧ (bufsP t).fours.1 ≠ 0 ∧ (bufsP t).fours.1.toNat % 8 = 0) ∧
      (1024 < 2 ^ 63 ∧ (bufsP t).sixteens.1 ≠ 0 ∧ (bufsP t).sixteens.1.toNat % 8 = 0) ∧ (2 < 2 ^ 63 ∧ (bufsP t).ones.1 ≠ 0 ∧ (bufsP t).ones.1.toNat % 8 = 0) := by decide
  have wr : ∀ t < 3, (bufsP t).values.1.toNat + 24 * 16000 ≤ 2 ^ 64 ∧ (bufsP t).fours.1.toNat + 24 * 4096 ≤ 2 ^ 64 ∧ (bufsP t).sixteens.1.toNat + 24 * 1024 ≤ 2 ^ 64 ∧
      (bufsP t).ones.1.toNat + 16 * 1 ≤ 2 ^ 64 := by decide
  obtain ⟨o1, o2, o3, o4⟩ := ok t ht
  obtain ⟨w1, w2, w3, w4⟩ := wr t ht
  have l1 := length_values (t / 2)
  have l2 : (layerE (t / 2) 2).length = 4096 := length_layer _ (by decide)
  have l3 : (layerE (t / 2) 4).length = 1024 := length_layer _ (by decide)
  rw [a0]
  refine leavesAt_of (get 0 rfl) ⟨?_, o1⟩ ⟨?_, o2⟩ ⟨?_, o3⟩ ⟨?_, o4⟩ ⟨?_, get 1 rfl⟩ ⟨?_, get 2 rfl⟩ ⟨?_, get 3 rfl⟩ ⟨w4, fun i hi ↦ ?_⟩
  · show (valuesE (t / 2)).length ≤ 16384
    omega
  · show (layerE (t / 2) 2).length ≤ 4096
    omega
  · show (layerE (t / 2) 4).length ≤ 1024
    omega
  · show 1 ≤ 2
    decide
  · show _ + 24 * (valuesE (t / 2)).length ≤ _
    rw [l1]
    exact w1
  · show _ + 24 * (layerE (t / 2) 2).length ≤ _
    rw [l2]
    exact w2
  · show _ + 24 * (layerE (t / 2) 4).length ≤ _
    rw [l3]
    exact w3
  · have hi : i < 1 := hi
    obtain rfl : i = 0 := by omega
    have g := get 4 rfl
    exact ⟨usizeAt_slice g 0 16000 (by simp [length_w]) (show ((w 16000 ++ w 16384).drop 0).take 8 = w 16000 by decide +kernel) (by decide),
      usizeAt_slice g 8 16384 (by simp [length_w]) (show ((w 16000 ++ w 16384).drop 8).take 8 = w 16384 by decide +kernel) (by decide)⟩

/-- **The precondition of `prove_products_with` holds**, and no thread of the pool writes what only the jobs read. -/
theorem products_pre : ProductsPre holeLib S (held σ) 2 pE wE cellW (scW C) argsP (entryP d) ∧
    ∀ q, WorkerMem (held σ) wE 2 tbE (entryP d).dmem q → ¬ InRegions (tlsIndexRegions [addrOf workerIdTlsIndexLabel] ++ vtableRegions (dispatchVtables (gkrVtables ++ fillEqVtables))) q := by
  have iT := oodIndex_mem.1
  have iW := oodIndex_mem.2
  have jobs : ∀ r ∈ tlsIndexRegions [addrOf workerIdTlsIndexLabel] ++ vtableRegions (dispatchVtables (gkrVtables ++ fillEqVtables)), Fix r := fun r hr ↦
    (List.mem_append.1 hr).elim (fix_index iW r) (fix_vtables r)
  have two : ∀ r ∈ tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)], Fix r := fun r hr ↦
    (List.mem_append.1 hr).elim (fix_index iT r) fun hr ↦ List.mem_singleton.1 hr ▸ fix_rc
  have twoApart : (tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(TranscriptTier.rcAddr, TranscriptTier.rcSize)]).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    refine List.pairwise_cons.2 ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩
    obtain rfl := List.mem_singleton.1 hr
    exact (link_ok h.hF).tlsOff _ iT _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨_, rc_in, rfl⟩)))
  have hr := region_arg
  have hrs := h.regions hr region_apart two twoApart
  have kArg : ∀ r ∈ regionsP, Kind sizesP r := fun r hx ↦ .inl (hr r hx)
  have index := h.index iT
  refine ⟨?_, fun q hq ⟨r, hx, hin⟩ ↦ (h.fix_ok (jobs r hx).2 hin).work (.inr hq)⟩
  unfold ProductsPre
  dsimp only
  rw [regions_eq]
  refine ⟨rfl, show (0x800008#64).toNat % 16 = 8 by decide, h.rt, h.ready, fun i hi ↦ (h.arg_ok (hr (0x201000#64, 96) List.mem_cons_self) (ProverAsm.Runtime.inRange_add hi)).mapped, fun t ↦ ⟨leaves_entry h t.val t.isLt, vecs_of _⟩, fun b hb ↦ (h.heap.live b).2 (.inl (by
      rw [blocks_eq]
      exact taken_sub b hb)), ?_, ps_entry h, ⟨h.tables tables_in, fun q ⟨r, hx, hq⟩ ⟨r', hx', hq'⟩ ↦ ?_⟩,
    h.vtables fun v hv ↦ ⟨(slots_in v hv).1, read_fixed (l := (v.1, vtableCall + 8)) (slots_in v hv).2⟩, h.panic kArg, h.rodata fun r hx ↦ ?_, ?_, h.scratch fun r hx ↦ ?_, h.regsOff,
    h.shared fun r hx ↦ ?_, index.1, index.2.2, h.inTask, h.index iW, h.rodata fun r hx ↦ .inl (jobs r hx).2, h.regionsRo hr region_apart jobs, h.scratch fun r hx ↦ .inr (.inr (jobs r hx))⟩
  · show 14 = LeanVM.log2Ceil (valuesE 0).length
    rw [length_values]
    decide
  · have h1 := args_ok.byte (hr r' hx') hq'
    have h2 := ProverAsm.Witness.WriterStart.image_where h.hF (List.mem_append_left _ (fix_tables r hx).2) hq
    omega
  · rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact .inl (fix_tables r hx).2
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact .inr rfl
        · exact .inl (List.mem_singleton.1 hx ▸ fix_rc.2)
    · exact .inl (fix_index iT r hx).2
  · rw [List.append_assoc]
    exact hrs
  · rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · exact (List.mem_append.1 hx).imp (hr r) fun hx ↦ .inl (List.mem_singleton.1 hx)
      · exact .inr (.inr (fix_index iT r hx))
    · exact .inr (.inr (List.mem_singleton.1 hx ▸ fix_rc))
  · rcases List.mem_append.1 hx with hx | hx
    · rcases List.mem_append.1 hx with hx | hx
      · rcases List.mem_append.1 hx with hx | hx
        · exact (List.mem_append.1 hx).imp (hr r) fun hx ↦ .inl (List.mem_singleton.1 hx)
        · exact .inr (.inr ⟨fix_index iT r hx, List.mem_append_left _ (List.mem_append_left _ hx)⟩)
      · exact .inr (.inr ⟨List.mem_singleton.1 hx ▸ fix_rc, List.mem_append_left _ (List.mem_append_right _ hx)⟩)
    · exact .inr (.inr ⟨fix_tables r hx, List.mem_append_right _ hx⟩)

/-- **The entry of `prove_products_with`, with each of its clauses.** -/
theorem products_call : ProductsCall holeLib S (held σ) 2 pE wE tbP cellW (scW C) argsP (entryP d) where
  pre := (products_pre h).1
  tbs := WarmProve.tb_eq.symm
  root := rfl
  threads := by unfold FewThreads; decide
  proof := by
    show (List.replicate 32 (7 : UInt8)).length < 2 ^ 32
    rw [List.length_replicate]
    decide
  vtablesOff q := fun ⟨r, hr, hq⟩ ↦ (h.fix_ok (fix_vtables r hr).2 hq).work
  runs t r hr := by
    obtain rfl := List.mem_singleton.1 hr
    exact Nat.le_refl _
  small := by
    show 14 ≤ 56
    decide
  constants := by
    refine ⟨h.scratch fun r hr ↦ .inr (.inr ((List.mem_append.1 hr).elim (fix_tables r) (fix_index oodIndex_mem.2 r))), fun ⟨r, hr, hq⟩ ↦ ?_, fun r hr ↦ (h.reg (.inr (.inr (fix_tables r hr)))).2.2⟩
    have h1 := ProverAsm.Witness.WriterStart.task_at h.hF (q := tbP + addrOf inTaskDtpoffLabel) (by unfold InRange; rw [BitVec.sub_self]; decide)
    have h2 := ProverAsm.Witness.WriterStart.image_where h.hF (List.mem_append_left _ (fix_tables r hr).2) hq
    omega

end

/-! ## On the host -/

section

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost ProverAsm.Witness.Place.All

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

theorem placed_products : ∃ k, Placed productsCode k :=
  PlacedLists.busFns_of (fun _ h ↦ placed2 h) (ProverX64V3Clmul.Bus.GkrProveProductsWith.entryLabel, _) (List.mem_of_getElem? (i := 30) rfl)

/-- **All premises of a row of `prove_products_with` hold together**, for each condition `need` that these arguments meet. -/
theorem products_met {need : ProductsArgs → Prop} (hn : need argsP) : ProductsMet need := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨σ, d, H⟩ := heap_exists (G := slotOf) (C := startOf cellsAt) hostFacts2 args_ok
  have h := at_entry (S := 72576) hostFacts2 ColdFill.threads2 H (by decide)
  obtain ⟨k, hk⟩ := placed_products
  exact ⟨host2, holeLib, _, _, tbP, _, _, k, 72576, held σ, 2, pE, wE, _, argsP, entryP d, ⟨Nat.le_refl 2, h.second, h.ready, rfl⟩, holeOff_lib, busCalls_two _, hk, by decide, rfl, rfl, hn, products_call h⟩

end

/-- **C8.04 has a state**: for each step `j` whose layers have four children a row and each round `r` of it, all premises of the row hold together. At `j = 6` the layers have `2 ^ 14` values, in `2 ^ 12` rows. -/
theorem round_loop_head_met {j r : Nat} (h1 : 1 ≤ j) (h6 : j ≤ 6) (hr : r < 2 * j) : ProductsMet fun g ↦ 2 ≤ leftAt g.D j ∧ leftAt g.D j % 2 = 0 ∧ r < g.D - leftAt g.D j := by
  have h : ∀ j < 7, 1 ≤ j → 2 ≤ leftAt 14 j ∧ leftAt 14 j % 2 = 0 ∧ 2 * j = 14 - leftAt 14 j := by decide
  obtain ⟨a, b, c⟩ := h j (by omega) h1
  exact products_met ⟨a, b, by show r < 14 - leftAt 14 j; omega⟩

/-- **C8.05 has a state**: all premises of the row hold together. -/
theorem products_return_met : ProductsMet fun g ↦ 0 < g.D := products_met (by decide)

/-- **The premises are those of the row**: a row with the condition `need` speaks of a run from such a state. -/
theorem ProductsMet.run {need : ProductsArgs → Prop} (h : ProductsMet need)
    {Cut : [Host] → (k S : Nat) → (σ : RtState) → (T : Nat) → (pool wp : BitVec 64) → (sc : Scratches) → (g : ProductsArgs) → (m0 : MachineData) → MachineState → Prop}
    (hrow : ∀ [Host] (rt : Runtime) (S0 Sw : Nat) (tb cell : BitVec 64) (offS : Nat), FromProducts rt S0 Sw tb cell offS need Cut) :
    ∃ (_ : Host) (k S : Nat) (σ : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (g : ProductsArgs) (m0 : MachineData), 2 ≤ T ∧ need g ∧
      Eventually (step1 Host.exe) (fun st ↦ Cut k S σ T pool wp sc g m0 st ∨ StageStop (ProverAsm.Contract.Prove.Cut.stageOf productsCode k 0 productsCode.length) ⟨m0, Kraken.label! proveProductsLabel⟩ st)
        ⟨m0, Kraken.label! proveProductsLabel⟩ := by
  obtain ⟨hH, rt, S0, Sw, tb, cell, offS, k, S, σ, T, pool, wp, sc, g, m0, ⟨h2, -⟩, -, hL, hk, hS, hb, ho, hn, hc⟩ := h
  exact ⟨hH, k, S, σ, T, pool, wp, sc, g, m0, h2, hn, hrow rt S0 Sw tb cell offS hL k hk S σ T pool wp sc g m0 hS hb ho hn hc⟩

end

#guard_axioms products_met
#guard_axioms round_loop_head_met
#guard_axioms products_return_met
#guard_axioms ProductsMet.run

end ProverAsm.Witness.ProductsTwo
