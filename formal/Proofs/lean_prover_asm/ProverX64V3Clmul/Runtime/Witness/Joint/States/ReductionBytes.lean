import ProverX64V3Clmul.Runtime.Witness.Joint.States.RebuildCut
import ProverX64V3Clmul.Runtime.Witness.Joint.States.KeccakValues
import ProverX64V3Clmul.Runtime.Witness.Joint.States.KeccakTwo.Mem
import ProverAsm.Heavy

/-!
# The bytes at the call of `Witness::prove`, for the cut's state

- `vecE_rd`, `ks_rd`: a vector or a column in memory, read through the bytes `R` that the callee only reads;
- `witness_none`: with no step, the rebuilt witness has one extent of no block, and its padding is one block;
- `witE`: that witness: its 88 bytes in the frame at 480, its extent and the words of the padding in two more blocks;
- `partsK`: the blocks and the bytes. The bus's result is no more in the frame, as `from_committed` wrote over it.
-/

namespace ProverAsm.Witness.ReductionCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows
open ProverAsm.Model.Bus.Stages
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.SmallInput ProverAsm.Witness.BusCut
open ProverAsm.Witness.BusTwo hiding At
open ProverAsm.Witness.BusEntry (hdr length_w holdsAt_append es)
open ProverAsm.Witness.LayoutBuild (length_ws)
open ProverAsm.Witness.Commit (Ent w LayOk usizeAt_of noWrap_of)
open ProverAsm.Witness.StepState ProverAsm.Witness.TablesCut ProverAsm.Witness.RebuildCut
open ProverAsm.Witness.KeccakValues (Covers)
open ProverAsm.Witness.X64.FromCommitted (natAt_mk)
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)
open ProverX64V3Clmul.KeccakGkr.Prove (WitnessMAt ExtentAt blockWords)
open ProverAsm.Model.KeccakGkr.Stage (stageWitness)
open XmssAsm.Witness (HoldsAt)
open ProverX64V3Clmul.Shim.ProveJoin.BusInputs (length_E)

set_option maxRecDepth 100000

/-! ## Reading through `R` -/

/-- A part of a region. -/
theorem _root_.ProverAsm.Witness.KeccakValues.Covers.part {R : BitVec 64 → Prop} {a : BitVec 64} {n : Nat} (h : Covers R a n) {o k : Nat} (hk : o + k ≤ n) : Covers R (off a o) k := by
  have h1 := h.1
  refine ⟨?_, h.sub hk⟩
  have : (off a o).toNat ≤ a.toNat + o := by unfold off; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  omega

section
variable {R : BitVec 64 → Prop} {d : DataMem} {a p : BitVec 64}

theorem nat_rd {v : Nat} (h : UsizeAt d a v) (hR : ∀ q, InRange a 8 q → R q) : NatAt R d a 8 v := natAt_mk (ProverAsm.Bus.X64.wordAt_of_usizeAt h) hR

theorem bytesE_eq (x : E) : E.toBytes x = KeccakTwo.bytesE x := by
  unfold E.toBytes KeccakTwo.bytesE
  rw [ProverAsm.Commit.X64.Ood.leBytes_lane, ProverAsm.Commit.X64.Ood.leBytes_lane, ProverAsm.Commit.X64.Ood.leBytes_lane]
  rfl

theorem f192_rd {x : E} (h : BytesAt d a x.toBytes) (hR : ∀ i < 24, R (a + BitVec.ofNat 64 i)) : F192At R d a x := KeccakTwo.f192_at (by rw [← bytesE_eq]; exact h) hR

/-- The address of an element. -/
theorem elem_at {o : Nat} : BitVec.ofNat 64 (a.toNat + o) = a + BitVec.ofNat 64 o := by rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **A `Vec` of scalars**, its words and its elements bytes of `R`. -/
theorem vecE_rd {xs : List E} (h : ProverAsm.Statement.Bus.VecEAt d a p xs) (ha : Covers R a 24) (hp : Covers R p (24 * xs.length)) : ProverAsm.Statement.VecEAt R d a xs := by
  obtain ⟨⟨cap, h0, h1, h2, hc, hc', hn, h8⟩, -, he⟩ := h
  have hb := hp.1
  refine ⟨cap, p.toNat, nat_rd h0 fun q hq ↦ ?_, nat_rd h1 fun q hq ↦ ha.sub (o := 8) (by decide) q hq, nat_rd h2 fun q hq ↦ ha.sub (o := 16) (by decide) q hq, hc, hc', fun e ↦ hn (BitVec.eq_of_toNat_eq e), h8, by omega, fun i hi ↦ ?_⟩
  · exact ha.sub (o := 0) (k := 8) (by decide) q (by rwa [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _])
  · rw [elem_at]
    refine f192_rd (KeccakTwo.at_flat length_E he i hi) fun j hj ↦ ?_
    exact hp.sub (o := 24 * i) (k := 24) (by omega) _ (ProverAsm.Runtime.inRange_add hj)

/-- **A column**, its words bytes of `R`. -/
theorem ks_rd {xs : List K} (h : KsAt d p xs) (hp : Covers R p (8 * xs.length)) (hn : p ≠ 0) (h8 : p.toNat % 8 = 0) : SliceAt 8 8 (KAt R) d p.toNat xs := by
  have hb := hp.1
  refine ⟨fun e ↦ hn (BitVec.eq_of_toNat_eq e), h8, by omega, fun i hi ↦ ?_⟩
  have hx := KeccakTwo.at_flat KeccakTwo.length_bytesK h.2 i hi
  rw [elem_at]
  refine KeccakTwo.nat_at (UInt64.toNat_lt _) ?_ fun j hj ↦ hp.sub (o := 8 * i) (k := 8) (by omega) _ (ProverAsm.Runtime.inRange_add hj)
  rw [ProverAsm.Commit.X64.Ood.leBytes_lane]
  exact hx

/-- The bytes of the first `n` words of `f`. -/
@[irreducible] def wordsB (n : Nat) (f : Nat → UInt64) : List UInt8 := (List.range n).flatMap fun i ↦ w (f i).toNat

theorem length_wordsB (n : Nat) (f : Nat → UInt64) : (wordsB n f).length = 8 * n := by
  unfold wordsB
  rw [KeccakTwo.length_flat (n := 8) (fun _ ↦ length_w _), List.length_range]

/-- A list of words. -/
theorem words_rd {n : Nat} {f : Nat → UInt64} {cap : Nat} (h0 : UsizeAt d a cap) (h1 : UsizeAt d (off a 8) p.toNat) (h2 : UsizeAt d (off a 16) n) (hc : n ≤ cap ∧ cap < 2 ^ 63 ∧ p ≠ 0 ∧ p.toNat % 8 = 0)
    (h : HoldsAt d p (wordsB n f)) (ha : Covers R a 24) (hp : Covers R p (8 * n)) :
    ProverAsm.Statement.VecAt R 8 8 (fun d p (w : UInt64) ↦ NatAt R d p 8 w.toNat) d a ((List.range n).map f) := by
  have hb := hp.1
  unfold wordsB at h
  have hl : ((List.range n).map f).length = n := by rw [List.length_map, List.length_range]
  refine ⟨cap, p.toNat, nat_rd h0 fun q hq ↦ ?_, nat_rd h1 fun q hq ↦ ha.sub (o := 8) (by decide) q hq, nat_rd (by rw [hl]; exact h2) fun q hq ↦ ha.sub (o := 16) (by decide) q hq, by rw [hl]; exact hc.1, hc.2.1,
    fun e ↦ hc.2.2.1 (BitVec.eq_of_toNat_eq e), hc.2.2.2, by rw [hl]; omega, fun i hi ↦ ?_⟩
  · exact ha.sub (o := 0) (k := 8) (by decide) q (by rwa [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _])
  · rw [hl] at hi
    have hx := KeccakTwo.at_flat (n := 8) (f := fun i ↦ w (f i).toNat) (fun _ ↦ length_w _) h i (by rw [List.length_range]; exact hi)
    rw [List.getElem_range] at hx
    rw [List.getElem_map, List.getElem_range, elem_at]
    exact nat_rd (usizeAt_of hx (UInt64.toNat_lt _)) fun q hq ↦ hp.sub (o := 8 * i) (k := 8) (by omega) _ hq

end

/-! ## The witness -/

/-- **The rebuilt witness of no step**: one extent of no block, and a block of padding. -/
theorem witness_none (col : Array K) (fresh : ProverAsm.Model.KeccakGkr.Witness.Buf) : ∃ f g, stageWitness 0 col fresh = ⟨⟨9, 12⟩, [⟨0, 0, f⟩], 0, some ⟨0, 1, g⟩⟩ := by
  have hs : ProverAsm.Model.KeccakGkr.Stage.toGkrShape (ProverAsm.Model.Orch.shape 0) = ⟨9, 12⟩ := by
    obtain ⟨h1, h2⟩ := shape0
    generalize ProverAsm.Model.KeccakGkr.Stage.toGkrShape (ProverAsm.Model.Orch.shape 0) = s at h1 h2
    obtain ⟨n, k⟩ := s
    obtain rfl : n = 9 := h1
    obtain rfl : k = 12 := h2
    rfl
  unfold stageWitness
  rw [hs]
  simp only [ProverAsm.Model.KeccakGkr.Witness.fromCommitted, ProverAsm.Model.KeccakGkr.Witness.padding]
  rw [ite_eq_left (by decide)]
  exact ⟨_, _, rfl⟩

/-- The extent and the padding's words. -/
def aX : BitVec 64 := 0x116df650#64
def aG : BitVec 64 := 0x116df690#64
def sizesX : List Nat := [40, 2560000]
def newX : List (BitVec 64 × Nat) := [(aX, 40), (aG, 2560000)]

theorem newX_eq : nexts 0x11684ec0 sizesO = 0x116df640 ∧ blocksAt 0x116df640 sizesX = newX ∧ nexts 0x116df640 sizesX ≤ 0x1c000000 ∧ (∀ n ∈ sizesX, 0 < n) ∧ LayOk newX ∧ ∀ r ∈ newX, 0 < r.2 := by decide +kernel

/-- The words of the witness and of its extent. -/
def witW : List Nat := [1, aX.toNat, 1, 320000, aG.toNat, 320000, 0, 1, 9, 12, 0]
def extW : List Nat := [0, 8, 0, 0, 0]

/-- **The witness.** -/
def witE (g : Nat → UInt64) : List Ent := [(fA 480, 88, witW.flatMap w), (aX, 40, extW.flatMap w), (aG, 2560000, wordsB 320000 g)]

def regsX : List (BitVec 64 × Nat) := [(fA 480, 88), (aX, 40), (aG, 2560000)]

theorem places_wit {g : Nat → UInt64} : (witE g).map (fun e ↦ (e.1, e.2.1)) = regsX := rfl

theorem wit_len {g : Nat → UInt64} : ∀ e ∈ witE g, e.2.2.length = e.2.1 := by
  intro e he
  simp only [witE, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact length_ws _
  · exact length_ws _
  · exact length_wordsB _ _

section
variable {R : BitVec 64 → Prop} {d : DataMem} {f g : Nat → UInt64}

/-- **The witness in memory**, its bytes in `R`. -/
theorem witness_rd (H : ∀ e ∈ witE g, HoldsAt d e.1 e.2.2) (h1 : Covers R (fA 480) 88) (h2 : Covers R aX 40) (h3 : Covers R aG 2560000) : WitnessMAt R d (fA 480) ⟨⟨9, 12⟩, [⟨0, 0, f⟩], 0, some ⟨0, 1, g⟩⟩ := by
  have hw := H (fA 480, 88, witW.flatMap w) List.mem_cons_self
  have hx := H (aX, 40, extW.flatMap w) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hg := H (aG, 2560000, wordsB 320000 g) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have W : ∀ k (hk : k < 11), UsizeAt d (off (fA 480) (8 * k)) (witW[k]'hk) := fun k hk ↦ usizeAt_of (KeccakTwo.at_flat (f := w) (fun _ ↦ length_w _) hw k hk) (by revert k; decide)
  have X : ∀ k (hk : k < 5), UsizeAt d (off aX (8 * k)) (extW[k]'hk) := fun k hk ↦ usizeAt_of (KeccakTwo.at_flat (f := w) (fun _ ↦ length_w _) hx k hk) (by revert k; decide)
  have rW : ∀ k < 11, ∀ q, InRange (at' (fA 480) (8 * k)) 8 q → R q := fun k hk ↦ h1.sub (by omega)
  have rX : ∀ k < 5, ∀ q, InRange (at' aX (8 * k)) 8 q → R q := fun k hk ↦ h2.sub (by omega)
  have z : ∀ a : BitVec 64, off a (8 * 0) = a := fun a ↦ BitVec.add_zero a
  have cX : Covers R aX 24 := ⟨by decide, fun q hq ↦ h2.2 q (Nat.lt_of_lt_of_le hq (by decide))⟩
  have cP : Covers R (at' (fA 480) 24) 24 := ⟨by decide, h1.sub (o := 24) (by decide)⟩
  have hsum : ∀ a b, off (off (fA 480) a) b = off (fA 480) (a + b) := fun a b ↦ by unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hsum' : ∀ b, at' (at' (fA 480) 24) b = at' (fA 480) (24 + b) := fun b ↦ hsum 24 b
  refine ⟨⟨1, aX.toNat, nat_rd (z (fA 480) ▸ W 0 (by decide)) (fun q hq ↦ rW 0 (by decide) q (by rwa [show at' (fA 480) (8 * 0) = fA 480 from z _])), nat_rd (W 1 (by decide)) (rW 1 (by decide)), nat_rd (W 2 (by decide)) (rW 2 (by decide)),
      Nat.le_refl 1, show 1 < 2 ^ 63 by decide, by decide, by decide, show aX.toNat + 40 * 1 ≤ 2 ^ 64 by decide, fun i hi ↦ ?_⟩, ⟨?_, ?_, ?_⟩, nat_rd (W 8 (by decide)) (rW 8 (by decide)), nat_rd (W 9 (by decide)) (rW 9 (by decide)), nat_rd (W 10 (by decide)) (rW 10 (by decide))⟩
  · obtain rfl : i = 0 := by
      have : i < 1 := hi
      omega
    rw [show BitVec.ofNat 64 (aX.toNat + 40 * 0) = aX by decide]
    refine ⟨?_, nat_rd (X 3 (by decide)) (rX 3 (by decide)), nat_rd (X 4 (by decide)) (rX 4 (by decide))⟩
    exact words_rd (p := 8#64) (n := 0) (cap := 0) (f := f) (z aX ▸ X 0 (by decide)) (X 1 (by decide)) (X 2 (by decide)) (by decide) (fun i hi ↦ absurd hi (by rw [length_wordsB]; exact Nat.not_lt_zero i)) cX ⟨by decide, fun q hq ↦ absurd hq (Nat.not_lt_zero _)⟩
  · show ProverAsm.Statement.VecAt R 8 8 _ d _ ((List.range (blockWords * 1)).map g)
    rw [show blockWords * 1 = 320000 by decide]
    refine words_rd (p := aG) (n := 320000) (f := g) (cap := 320000) (W 3 (by decide)) ?_ ?_ (by decide) hg cP h3
    · exact hsum 24 8 ▸ W 4 (by decide)
    · exact hsum 24 16 ▸ W 5 (by decide)
  · rw [hsum']
    exact nat_rd (W 6 (by decide)) (rW 6 (by decide))
  · rw [hsum']
    exact nat_rd (W 7 (by decide)) (rW 7 (by decide))

end

/-- **The output claim**, with the places of its three buffers. -/
theorem output_ptr {d : DataMem} {cs : List ProverAsm.Statement.Whir.StackPoint} {o : ProverAsm.Model.Orch.OutputClaim} (H : ∀ e ∈ newE cs o, HoldsAt d e.1 e.2.2)
    (hs : o.inst.length ≤ 9 ∧ o.weights.length = 1600 ∧ o.blockWeights.size = 4096) : ProverAsm.Statement.Bus.VecEAt d (fA 1712) aI o.inst ∧ ProverAsm.Statement.Bus.VecEAt d (off (fA 1712) 24) aW o.weights ∧
      ProverAsm.Statement.Bus.VecEAt d (off (fA 1712) 48) aB o.blockWeights.toList ∧ BytesAt d (off (fA 1712) 72) o.value.toBytes := by
  obtain ⟨⟨p1, v1, -⟩, ⟨p2, v2, -⟩, ⟨p3, v3, -⟩, v4⟩ := output_in H hs (own := newO) fun _ h ↦ h
  have g := new_at H (e := (fA 1712, 96, hdr 42 aI o.inst.length ++ hdr 1600 aW 1600 ++ hdr 4096 aB 4096 ++ o.value.toBytes)) 1 rfl
  obtain ⟨g12, g3⟩ := holdsAt_append (holdsAt_append g).1
  obtain ⟨g1, g2⟩ := holdsAt_append g12
  rw [ProverAsm.Witness.BusEntry.length_hdr] at g2
  rw [List.length_append, ProverAsm.Witness.BusEntry.length_hdr, ProverAsm.Witness.BusEntry.length_hdr] at g3
  have u1 := (ProverAsm.Witness.BusEntry.vecAt_of g1 ⟨by omega, by decide, by decide, by decide⟩).1
  have u2 := (ProverAsm.Witness.BusEntry.vecAt_of g2 ⟨by decide, by decide, by decide, by decide⟩).1
  have u3 := (ProverAsm.Witness.BusEntry.vecAt_of g3 ⟨by decide, by decide, by decide, by decide⟩).1
  obtain rfl := (ProverAsm.Contract.Layout.vec_unique v1.1 u1).1
  obtain rfl := (ProverAsm.Contract.Layout.vec_unique v2.1 u2).1
  obtain rfl := (ProverAsm.Contract.Layout.vec_unique v3.1 u3).1
  exact ⟨v1, v2, v3, v4⟩

/-! ## The blocks and the bytes -/

/-- **Fewer bytes.** -/
theorem _root_.ProverAsm.Witness.BodyState.Parts.sub {W : Witness} {sizes : List Nat} {own : List (BitVec 64 × Nat)} {es es' : List Ent} (P : Parts W sizes own es) (h : es'.Sublist es)
    (hs : ∀ o ∈ [2888, 2896, 2904, 2912, 2920, 2928], ((fA o, 8, w 0) : Ent) ∈ es') : Parts W sizes own es' where
  honest := P.honest
  args :=
    have hm : ∀ e ∈ progE W ++ es', e ∈ progE W ++ es := fun e he ↦ (List.mem_append.1 he).elim (List.mem_append_left _) fun he ↦ List.mem_append_right _ (h.subset he)
    { pos := P.args.pos
      room := P.args.room
      len := fun e he ↦ P.args.len e (hm e he)
      lay := ⟨fun r hr ↦ by
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 hr
          exact P.args.lay.1 _ (List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) (hm e he)), P.args.lay.2.sublist ((List.Sublist.append_left h _).map _)⟩
      place := fun e he ↦ P.args.place e (hm e he) }
  blocks := P.blocks
  lay := P.lay
  at' := P.at'
  pos := P.pos
  rest := fun e he ↦ P.rest e (h.subset he)
  saved := hs

section
variable {W : Witness} {z : List E × E} {ps : ProverState} {sp sp4 : Sponge} {q : List K} {a : BalanceArgs} {s : BusState} {xi : E} {pf : List UInt8} {ret : Nat} {cs : List ProverAsm.Statement.Whir.StackPoint}
  {o : ProverAsm.Model.Orch.OutputClaim} {g : Nat → UInt64}

/-- The bytes without the bus's result. -/
def restU (W : Witness) (z : List E × E) (ps : ProverState) (q : List K) (a : BalanceArgs) (s : BusState) (xi : E) (ret : Nat) (sp1 : Sponge) (pf : List UInt8) (cs : List ProverAsm.Statement.Whir.StackPoint)
    (o : ProverAsm.Model.Orch.OutputClaim) : List Ent := (fixE W z ps q ++ (liveF W ++ (callE ret sp1 pf ++ inputE a s xi))) ++ newE cs o

def regsU : List (BitVec 64 × Nat) := (regsFix ++ (ownC ++ (regsLive ++ (regsCall ++ regsIn)))) ++ regsO

theorem places_u : (restU W z ps q a s xi ret sp4 pf cs o).map (fun e ↦ (e.1, e.2.1)) = regsU := by
  have e1 : (fixE W z ps q).map (fun e ↦ (e.1, e.2.1)) = regsFix ++ ownC := by
    unfold fixE regsFix heapE ownC
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, List.append_assoc]
    rfl
  unfold restU regsU
  rw [List.map_append, List.map_append, List.map_append, List.map_append, e1, places_new]
  simp only [List.append_assoc]
  rfl

theorem saved_fix : ∀ o ∈ [2888, 2896, 2904, 2912, 2920, 2928], ((fA o, 8, w 0) : Ent) ∈ fixE W z ps q := fun o ho ↦
  List.mem_append_left _ (List.mem_map.2 ⟨(o, 0), (show ∀ o ∈ [2888, 2896, 2904, 2912, 2920, 2928], (o, 0) ∈ CommitTwo.fw by decide +kernel) o ho, rfl⟩)

theorem partsU (P : Parts W (sizesT ++ sizesO) (ownT ++ newO) (restT W z ps q a s xi ret sp4 pf ++ newE cs o)) : Parts W (sizesT ++ sizesO) (ownT ++ newO) (restU W z ps q a s xi ret sp4 pf cs o) :=
  P.sub (List.Sublist.append_right (List.Sublist.append_left (List.Sublist.append_left (List.Sublist.append_left (List.sublist_append_right _ _) _) _) _) _) fun o ho ↦ List.mem_append_left _ (List.mem_append_left _ (saved_fix o ho))

/-- The frame's places of the callee's objects are free. -/
theorem free_ok : ∀ r ∈ [(fA 480, 88), (fA 2640, 48)], (0x3FE480 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x3FF008) ∧ ∀ r' ∈ regsFix ++ (regsLive ++ (regsCall ++ (regsIn ++ regsO))), r' ∈ moreB ++ newB ∨ r' ∈ newO ∨ r'.1.toNat + r'.2 ≤ r.1.toNat ∨ r.1.toNat + r.2 ≤ r'.1.toNat := by decide +kernel

/-- A place of the frame that is free. -/
theorem free_at' {r : BitVec 64 × Nat} (hr : r ∈ [(fA 480, 88), (fA 2640, 48)]) : ∀ r' ∈ regsU, r' ∈ ownT ++ newO ∨ Apart r'.1 r'.2 r.1 r.2 := fun r' h' ↦ by
  have key : r' ∈ regsFix ++ (regsLive ++ (regsCall ++ (regsIn ++ regsO))) ∨ r' ∈ ownC := by
    unfold regsU at h'
    simp only [List.mem_append] at h' ⊢
    tauto
  rcases key with h | h
  · rcases (free_ok r hr).2 r' h with h | h | h
    · refine .inl (List.mem_append_left _ ((ownT_iff _).2 ?_))
      exact (List.mem_append.1 h).imp (List.mem_append_right _) id
    · exact .inl (List.mem_append_right _ h)
    · exact .inr h
  · exact .inl (List.mem_append_left _ ((ownT_iff _).2 (.inl (List.mem_append_left _ h))))

theorem next_o : nexts 0x10100750 (sizesT ++ sizesO) = 0x116df640 := by rw [(blocksAt_append _ _ _).2, nextT]; exact newX_eq.1

/-- **The blocks and the bytes of the cut.** -/
theorem partsK (P : Parts W (sizesT ++ sizesO) (ownT ++ newO) (restT W z ps q a s xi ret sp4 pf ++ newE cs o)) :
    Parts W ((sizesT ++ sizesO) ++ sizesX) ((ownT ++ newO) ++ newX) (restU W z ps q a s xi ret sp4 pf cs o ++ witE g) := by
  refine (partsU P).grow next_o newX_eq.2.1 newX_eq.2.2.1 newX_eq.2.2.2.1 ⟨newX_eq.2.2.2.2.1, newX_eq.2.2.2.2.2⟩ wit_len (by rw [places_wit]; decide) fun e he ↦ ?_
  have h : (e.1, e.2.1) ∈ regsX := by rw [← places_wit (g := g)]; exact List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
  rcases List.mem_cons.1 h with h | h
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    rw [h1, h2]
    refine .inl ⟨(free_ok _ List.mem_cons_self).1, fun e' he' ↦ free_at' List.mem_cons_self _ ?_⟩
    rw [← places_u (W := W) (z := z) (ps := ps) (q := q) (a := a) (s := s) (xi := xi) (ret := ret) (sp4 := sp4) (pf := pf) (cs := cs) (o := o)]
    exact List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he'
  · exact .inr h

end

#guard_axioms vecE_rd
#guard_axioms witness_rd
#guard_axioms partsK

end ProverAsm.Witness.ReductionCut
