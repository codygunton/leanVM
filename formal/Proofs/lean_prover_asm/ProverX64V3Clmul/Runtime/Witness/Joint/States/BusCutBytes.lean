import ProverX64V3Clmul.Runtime.Witness.Joint.States.CommitTwo
import ProverX64V3Clmul.Runtime.Witness.Joint.States.PlacedCols
import ProverAsm.Heavy

/-!
# The bytes of `prove_execution`'s state at its call of `prove_balance`

What the code between the end of the commitment and the call adds to the state of `CommitBytes.lean`: five heap blocks (`moreB`: the tables' spans, the 210 columns' slices, the three sides' owners), the words that name them, and the
return address with the eight stack arguments (`moreE`).

The columns are views (`bufP`): a column that the layout places is at its placement in the stack, a virtual one in its own block. `cols_in`, `owners_in`, `spans_in`, `sides_in`: each memory with the bytes holds the inputs of the call.
-/

namespace ProverAsm.Witness.BusCut

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open ProverAsm.Runtime ProverAsm.Statement.Bus ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.Balance ProverAsm.Model.Bus.Balance
open ProverAsm.Model.Transcript (ProverState)
open ProverAsm.Witness.BodyState ProverAsm.Witness.CommitTwo ProverAsm.Witness.BusTwo ProverAsm.Witness.SmallInput
open ProverAsm.Witness.BusEntry (hdr length_hdr length_w vecAt_of holdsAt_append)
open ProverAsm.Witness.Commit (Ent w LayOk)
open ProverAsm.Witness.LayoutBuild (length_ws usz_ws)
open ProverAsm.Witness.LayoutHeap (toB layoutW layoutW_length)
open ProverX64V3Clmul.Runtime.Witness.Joint (blocksAt nexts)
open XmssAsm.Witness (HoldsAt)

set_option maxRecDepth 100000

/-! ## The blocks -/

abbrev aSpans : BitVec 64 := 0x112439c0
abbrev aSlices : BitVec 64 := 0x11243a30
/-- The owners of side `s`. -/
def ownP (s : Nat) : BitVec 64 := BitVec.ofNat 64 (0x11244760 + 0x610 * s)

def moreB : List (BitVec 64 × Nat) := [(aSpans, 96), (aSlices, 3360), (ownP 0, 1536), (ownP 1, 1536), (ownP 2, 1536)]
def sizesD : List Nat := sizesC ++ moreB.map (·.2)
/-- **The held blocks.** -/
def ownD : List (BitVec 64 × Nat) := ownC ++ moreB

theorem next_eq : nexts hp0 sizesC = 0x112439b0 := by
  unfold sizesC
  rw [(blocksAt_append _ _ _).2, chain_at.2.1, layN]
  decide +kernel

theorem more_eq : blocksAt 0x112439b0 (moreB.map (·.2)) = moreB ∧ nexts 0x112439b0 (moreB.map (·.2)) ≤ 0x1fffff00 ∧ ∀ n ∈ moreB.map (·.2), 0 < n := by decide +kernel

theorem ownD_eq : blocksAt hp0 sizesD = ownD := by
  unfold sizesD ownD
  rw [(blocksAt_append _ _ _).1, own_eq, next_eq, more_eq.1]

theorem moreB_ok : LayOk moreB ∧ (∀ r ∈ moreB, 0x112439c0 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x11246000 ∧ 0 < r.2) ∧ moreB.Nodup := by decide +kernel

/-- The blocks of the commitment's end are before them. -/
theorem ownC_le : ∀ r ∈ ownC, r.1.toNat + r.2 ≤ 0x112439b0 := by
  intro r hr
  rcases List.mem_append.1 hr with h | h
  · have := toB_at h; omega
  · exact (show ∀ r ∈ regsR, r.1.toNat + r.2 ≤ 0x112439b0 by decide +kernel) r h

theorem ownD_lay : LayOk ownD := lay_append (m := 0x112439b0) own_lay moreB_ok.1 ownC_le fun r h ↦ by have := (moreB_ok.2.1 r h).1; omega

/-! ## The columns -/

/-- **Where column `c` is.** -/
def bufP (W : Witness) (c : Nat) : BitVec 64 := match W.layout.placements.getD c none with
  | some p => off aQ (8 * p.index)
  | none => colP (c - 116)

/-- The columns' buffers and words. -/
def bufsP (W : Witness) : List (BitVec 64) := (List.range 210).map (bufP W)
def colsP (W : Witness) : List (List K) := W.cols.toList.map (·.toList)

/-- Word `i` of the `Layout`. -/
def layoutWord (i : Nat) : Nat := (layoutW hp0 L1).getD i 0
/-- The blocks of side `s`. -/
def sideP (s : Nat) : BitVec 64 := BitVec.ofNat 64 (layoutWord (3 * s + 1))

/-! ## The bytes -/

/-- The return address and the eight stack arguments. -/
def argsD (W : Witness) (ret : Nat) : List Nat := [ret, (sidesOf W.layout).2.2.length, aSlices.toNat, 210, 0x101000, 32, 0x3FE490 + 1264, aSpans.toNat, 0x3FE490 + 960]

/-- The slices. -/
def slicesD (W : Witness) : List UInt8 := chunks 210 fun i ↦ w (bufP W i).toNat ++ w ((colsP W).getD i []).length

/-- The owners' three `Vec`s, and one side's. -/
def ownHdrD (W : Witness) : List UInt8 := chunks 3 fun s ↦ hdr 64 (ownP s) ((ownersOfLayout W.layout).getD s []).length
def ownDataD (W : Witness) (s : Nat) : List UInt8 := pad 1536 (chunks ((ownersOfLayout W.layout).getD s []).length fun b ↦ optBytes (((ownersOfLayout W.layout).getD s []).getD b none))

/-- **The words and the blocks that live to the end of the function.** -/
def liveF (W : Witness) : List Ent := [
  (fA 96, 8, w aSpans.toNat), (fA 120, 8, w aSlices.toNat), (fA 144, 8, w 210), (fA 1264, 72, ownHdrD W),
  (aSpans, 96, spanWs.flatMap w), (aSlices, 3360, slicesD W), (ownP 0, 1536, ownDataD W 0), (ownP 1, 1536, ownDataD W 1), (ownP 2, 1536, ownDataD W 2)]

/-- **The bytes that the code adds.** -/
def moreE (W : Witness) (ret : Nat) : List Ent := (0x3FE488#64, 72, (argsD W ret).flatMap w) :: liveF W

/-- **All bytes written since the entry.** -/
def restD (W : Witness) (z : List E × E) (ps : ProverState) (sp : Sponge) (q : List K) (ret : Nat) : List Ent := restC W z ps sp q ++ moreE W ret

def frameD : List (BitVec 64 × Nat) := [(0x3FE488#64, 72), (fA 96, 8), (fA 120, 8), (fA 144, 8), (fA 1264, 72)]

section
variable {W : Witness} {z : List E × E} {ps : ProverState} {sp : Sponge} {q : List K} {ret : Nat} {d : DataMem}

theorem more_regs : (moreE W ret).map (fun e ↦ (e.1, e.2.1)) = frameD ++ moreB := rfl

theorem colsP_ok (h : Honest W) : (colsP W).length = 210 ∧ (∀ c ∈ colsP W, c.length ≤ 2 ^ 15) ∧ ∀ i, ((colsP W).getD i []) = (W.cols.getD i #[]).toList := by
  obtain ⟨h1, h2⟩ := h.colsL
  refine ⟨h1, h2, fun i ↦ ?_⟩
  unfold colsP
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList, Array.getD_eq_getD_getElem?]
  cases W.cols[i]? <;> rfl

theorem col_le (h : Honest W) (i : Nat) : ((colsP W).getD i []).length ≤ 2 ^ 15 := col_getD (colsP_ok h).2.1 i

theorem ownHdrD_len : (ownHdrD W).length = 72 := chunks_len (s := 24) 3 fun _ _ ↦ length_hdr _ _ _
theorem slicesD_len : (slicesD W).length = 3360 := chunks_len (s := 16) 210 fun i _ ↦ by rw [List.length_append, length_w, length_w]
theorem argsB_len : ((argsD W ret).flatMap w).length = 72 := length_ws _

theorem more_len (h : Honest W) : ∀ e ∈ moreE W ret, e.2.2.length = e.2.1 := by
  obtain ⟨-, o2, -⟩ := h.owners
  have od : ∀ s < 3, (ownDataD W s).length = 1536 := fun s hs ↦ pad_len (by rw [chunks_len (s := 24) _ fun i _ ↦ length_opt _]; have := o2 s hs; omega)
  intro e he
  simp only [moreE, liveF, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact argsB_len
  · exact length_w _
  · exact length_w _
  · exact length_w _
  · exact ownHdrD_len
  · exact (length_ws _).trans (by rw [span_facts.2.1])
  · exact slicesD_len
  · exact od 0 (by decide)
  · exact od 1 (by decide)
  · exact od 2 (by decide)

theorem frame_ok : LayOk (regsL ++ frameD) ∧ ∀ r ∈ frameD, 0x3FE488 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x3FF008 := by decide +kernel

/-- **The bytes are the arguments of a call** of `Grown.lean`. -/
theorem argsD_ok (V : Vals W z ps sp q) : Grown.Args sizesD (progE W ++ restD W z ps sp q ret) where
  pos n hn := (List.mem_append.1 hn).elim (sizes_ok.1 n) (more_eq.2.2 n)
  room := by unfold sizesD; rw [(blocksAt_append _ _ _).2, next_eq]; exact more_eq.2.1
  len e he := by
    unfold restD at he
    rw [← List.append_assoc] at he
    exact (List.mem_append.1 he).elim (es_len V e) (more_len V.honest e)
  lay := by
    have e : (progE W ++ restD W z ps sp q ret).map (fun e ↦ (e.1, e.2.1)) = regsC ++ (frameD ++ moreB) := by
      unfold restD
      rw [← List.append_assoc, List.map_append, more_regs]
      exact congrArg (· ++ _) (regs_eq (W := W) (z := z) (ps := ps) (sp := sp) (q := q))
    rw [e]
    have hs : regsC = regsL ++ ownC := regs_split
    have hf := List.pairwise_append.1 frame_ok.1.2
    have hl : ∀ {a b : BitVec 64 × Nat}, a.1.toNat + a.2 ≤ 0x400000 → b ∈ ownD → a.1.toNat + a.2 ≤ b.1.toNat := fun h hb ↦ by
      rcases List.mem_append.1 hb with hb | hb
      · have := own_at hb; omega
      · have := moreB_ok.2.1 _ hb; omega
    have hfr : ∀ r ∈ frameD, r.1.toNat + r.2 ≤ 0x400000 := fun r hr ↦ by have := frame_ok.2 r hr; omega
    refine ⟨fun r hr ↦ ?_, List.pairwise_append.2 ⟨regs_lay.2, List.pairwise_append.2 ⟨hf.2.1, moreB_ok.1.2, fun a ha b hb ↦ .inl (hl (hfr a ha) (List.mem_append_right _ hb))⟩, fun a ha b hb ↦ ?_⟩⟩
    · rcases List.mem_append.1 hr with hr | hr
      · exact regs_lay.1 r hr
      · exact (List.mem_append.1 hr).elim (fun h ↦ frame_ok.1.1 r (List.mem_append_right _ h)) (moreB_ok.1.1 r)
    · rw [hs] at ha
      rcases List.mem_append.1 ha with ha | ha <;> rcases List.mem_append.1 hb with hb | hb
      · exact hf.2.2 a ha b hb
      · exact .inl (hl (regsL_ok.2 a ha).2.1 (List.mem_append_right _ hb))
      · exact .inr (hl (hfr b hb) (List.mem_append_left _ ha))
      · have h1 := ownC_le a ha
        have h2 := (moreB_ok.2.1 b hb).1
        exact .inl (by omega)
  place e he := by
    rw [show blocksAt 0x10100750 sizesD = ownD from ownD_eq]
    unfold restD at he
    rw [← List.append_assoc] at he
    rcases List.mem_append.1 he with he | he
    · refine ((argsC V).place e he).imp id fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_append_left _ ?_, h⟩
      rwa [show blocksAt 0x10100750 sizesC = ownC from own_eq] at hb
    · have hr : (e.1, e.2.1) ∈ frameD ++ moreB := by rw [← more_regs (W := W) (ret := ret)]; exact List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
      rcases List.mem_append.1 hr with h | h
      · have := frame_ok.2 _ h
        dsimp only at this
        exact .inl (by omega)
      · exact .inr ⟨_, List.mem_append_right _ h, rfl, Nat.le_refl _⟩

/-- **The blocks and the bytes of the cut.** -/
theorem partsD (V : Vals W z ps sp q) : Parts W sizesD ownD (restD W z ps sp q ret) where
  honest := V.honest
  args := argsD_ok V
  blocks b := by rw [show blocksAt 0x10100750 sizesD = ownD from ownD_eq]
  lay := ownD_lay
  at' r hr := by
    rcases List.mem_append.1 hr with h | h
    · exact (parts V).at' r h
    · have := moreB_ok.2.1 r h; omega
  pos r hr := (List.mem_append.1 hr).elim ((parts V).pos r) fun h ↦ (moreB_ok.2.1 r h).2.2
  rest e he := by
    rcases List.mem_append.1 he with he | he
    · exact ((parts V).rest e he).imp_right (List.mem_append_left _)
    · have hr : (e.1, e.2.1) ∈ frameD ++ moreB := by rw [← more_regs (W := W) (ret := ret)]; exact List.mem_map_of_mem (f := fun e : Ent ↦ (e.1, e.2.1)) he
      rcases List.mem_append.1 hr with h | h
      · have := frame_ok.2 _ h
        dsimp only at this
        exact .inl (by omega)
      · exact .inr (List.mem_append_right _ h)
  saved o ho := List.mem_append_left _ ((parts V).saved o ho)

/-! ## What a memory with the bytes holds -/

/-- **The words and the blocks that live to the end are in the memory `d`.** -/
def InLive (d : DataMem) (W : Witness) : Prop := ∀ e ∈ liveF W, HoldsAt d e.1 e.2.2

/-- A part of an array of words is in memory where the array is. -/
theorem holds_part {a : BitVec 64} {l c : List K} {k : Nat} (h : HoldsAt d a (l.flatMap K.toBytes)) (hl : k + c.length ≤ l.length) (hc : ∀ j < c.length, l.getD (k + j) 0 = c.getD j 0) :
    HoldsAt d (off a (8 * k)) (c.flatMap K.toBytes) := by
  have e : l = l.take k ++ (c ++ l.drop (k + c.length)) := by
    refine List.ext_getElem? fun i ↦ ?_
    have h1 : (l.take k).length = k := by rw [List.length_take]; omega
    rcases Nat.lt_or_ge i k with hi | hi
    · rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hi]
    · rw [List.getElem?_append_right (by omega), h1]
      rcases Nat.lt_or_ge (i - k) c.length with hj | hj
      · have := hc (i - k) hj
        rw [show k + (i - k) = i by omega, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hj] at this
        rw [List.getElem?_append_left hj, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hj, this]
      · rw [List.getElem?_append_right hj, List.getElem?_drop]
        congr 1
        omega
  rw [e, List.flatMap_append, List.flatMap_append] at h
  have h := (holdsAt_append h).2
  rw [length_ks, List.length_take, Nat.min_eq_left (by omega)] at h
  exact (holdsAt_append h).1

theorem colP_at {i : Nat} (hi : i < 63) : (colP i).toNat = 0x102835d0 + 0x40010 * i := by unfold colP; rw [BitVec.toNat_ofNat]; omega

/-- A column's buffer: at its placement, or its own block. -/
theorem buf_at (V : Vals W z ps sp q) {c : Nat} (hc : c < 210) :
    (∃ p, W.layout.placements.getD c none = some p ∧ bufP W c = off aQ (8 * p.index) ∧ (bufP W c).toNat = 0x1010e2e0 + 8 * p.index ∧ p.index + ((colsP W).getD c []).length ≤ 51200) ∨
      (W.layout.placements.getD c none = none ∧ 116 ≤ c ∧ c < 179 ∧ bufP W c = colP (c - 116)) := by
  rcases hp : W.layout.placements.getD c none with _ | p
  · have := (spare_iff V.honest hc).1 hp
    exact .inr ⟨rfl, this.1, this.2, by unfold bufP; rw [hp]⟩
  · have e : bufP W c = off aQ (8 * p.index) := by unfold bufP; rw [hp]
    have h := (placed_col V hp).1
    refine .inl ⟨p, rfl, e, ?_, by rw [(colsP_ok V.honest).2.2, Array.length_toList]; exact h⟩
    rw [e]
    show (0x1010e2e0#64 + BitVec.ofNat 64 (8 * p.index)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega

/-- **Each column is in memory.** -/
theorem col_in (V : Vals W z ps sp q) (hQ : HoldsAt d aQ (q.flatMap K.toBytes)) (hC : ∀ i < 63, KsAt d (colP i) (colL W (116 + i))) {c : Nat} (hc : c < 210) :
    KsAt d (bufP W c) ((colsP W).getD c []) ∧ bufP W c ≠ 0 ∧ (bufP W c).toNat % 8 = 0 := by
  have hl := col_le V.honest c
  rcases buf_at V hc with ⟨p, hp, e, ea, hle⟩ | ⟨-, h1, h2, e⟩
  · refine ⟨⟨by unfold NoWrap; omega, ?_⟩, fun h0 ↦ by rw [h0] at ea; simp at ea; omega, by omega⟩
    rw [e]
    refine holds_part hQ (by rw [V.len]; exact hle) fun j hj ↦ ?_
    rw [(colsP_ok V.honest).2.2] at hj ⊢
    rw [(placed_col V hp).2 j (by rwa [Array.length_toList] at hj), Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  · have ea := colP_at (i := c - 116) (by omega)
    rw [e]
    refine ⟨?_, fun h0 ↦ by rw [h0] at ea; simp at ea; omega, by omega⟩
    have := hC (c - 116) (by omega)
    rwa [show 116 + (c - 116) = c by omega] at this

/-- The same, from the bytes. -/
theorem col_mem (V : Vals W z ps sp q) (H : InMem d W z ps q) {c : Nat} (hc : c < 210) : KsAt d (bufP W c) ((colsP W).getD c []) ∧ bufP W c ≠ 0 ∧ (bufP W c).toNat % 8 = 0 :=
  col_in V (big H (e := (aQ, 409600, q.flatMap K.toBytes)) 0 rfl) (fun _ hi ↦ col_at H V.honest hi) hc

theorem bufs_get {c : Nat} (hc : c < 210) : (bufsP W).getD c 0 = bufP W c := by unfold bufsP; rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range]

/-- A virtual column's buffer. -/
theorem virt_buf (V : Vals W z ps sp q) {i : Nat} (hi : i < 210) (hp : W.layout.placements.getD i none = none) : 116 ≤ i ∧ i < 179 ∧ (bufsP W).getD i 0 = colP (i - 116) := by
  rcases buf_at V hi with ⟨p, hp', -⟩ | ⟨-, h1, h2, e⟩
  · rw [hp] at hp'; cases hp'
  · exact ⟨h1, h2, (bufs_get hi).trans e⟩

/-- **The columns' slices.** -/
theorem cols_in (V : Vals W z ps sp q) (hS : HoldsAt d aSlices (slicesD W)) (hQ : HoldsAt d aQ (q.flatMap K.toBytes)) (hC : ∀ i < 63, KsAt d (colP i) (colL W (116 + i))) :
    ColsAt d aSlices (bufsP W) (colsP W) := by
  have hn := (colsP_ok V.honest).1
  refine ⟨by rw [hn]; unfold NoWrap; decide, by rw [hn]; unfold bufsP; rw [List.length_map, List.length_range], fun i hi ↦ ?_⟩
  have hi' : i < 210 := by omega
  have hl := col_le V.honest i
  obtain ⟨⟨k1, k2⟩, k3, k4⟩ := col_in V hQ hC hi'
  obtain ⟨g1, g2⟩ := holdsAt_append (chunks_at (s := 16) 210 (fun i _ ↦ by rw [List.length_append, length_w, length_w]) hS i hi')
  rw [length_w] at g2
  have eb : (bufsP W).getD i 0 = bufP W i := by unfold bufsP; rw [List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ hi] at hl g2 k1 k2
  rw [eb]
  refine ⟨⟨(bufP W i).isLt, g1⟩, ⟨by omega, ?_⟩, k3, k4, k1, k2⟩
  have : off aSlices (16 * i + 8) = off aSlices (16 * i) + BitVec.ofNat 64 8 := by unfold off; rw [BitVec.add_assoc]; exact congrArg _ (BitVec.ofNat_add _ _)
  rw [this]
  exact g2

theorem ownP_at {s : Nat} (hs : s < 3) : (ownP s).toNat = 0x11244760 + 0x610 * s := by unfold ownP; rw [BitVec.toNat_ofNat]; omega

theorem own_vec (h : Honest W) (h1 : HoldsAt d (fA 1264) (ownHdrD W)) {s : Nat} (hs : s < 3) :
    VecAt d (off (fA 1264) (24 * s)) (ownP s) ((ownersOfLayout W.layout).getD s []).length ∧ UsizeAt d (off (fA 1264) (24 * s)) 64 := by
  have e := ownP_at hs
  have := h.owners.2.1 s hs
  exact vecAt_of (chunks_at (s := 24) 3 (fun _ _ ↦ length_hdr _ _ _) h1 s hs) ⟨this, by decide, fun h0 ↦ by rw [h0] at e; simp at e; omega, by omega⟩

/-- **The owners.** -/
theorem owners_in (h : Honest W) (h1 : HoldsAt d (fA 1264) (ownHdrD W)) (h2 : ∀ s < 3, HoldsAt d (ownP s) (ownDataD W s)) : OwnersAt d (fA 1264) (ownersOfLayout W.layout) := by
  obtain ⟨o1, -, o3⟩ := h.owners
  refine ⟨o1, fun s hs ↦ ⟨ownP s, (own_vec h h1 hs).1, fun b hb ↦ ?_⟩⟩
  have g := chunks_at (s := 24) _ (fun i _ ↦ length_opt _) (pad_at (h2 s hs)) b hb
  rw [List.getD_eq_getElem _ _ hb] at g
  exact opt_at (o3 s hs _ (List.getElem_mem hb)) g

/-- **The spans.** -/
theorem spans_in (h : HoldsAt d aSpans (spanWs.flatMap w)) : PairsAt d aSpans tableSpans := fun i hi ↦ by
  obtain ⟨n6, n12, hw, hg⟩ := span_facts
  have hi6 : i < 6 := by omega
  obtain ⟨g1, g2⟩ := hg i hi6
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by omega)] at g1 g2
  have e1 : spanWs[2 * i] = tableSpans[i].1 := Option.some.inj g1
  have e2 : spanWs[2 * i + 1] = tableSpans[i].2 := Option.some.inj g2
  have w1 : tableSpans[i].1 < 2 ^ 64 := by rw [← e1]; exact hw _ (List.getElem_mem _)
  have w2 : tableSpans[i].2 < 2 ^ 64 := by rw [← e2]; exact hw _ (List.getElem_mem _)
  exact ⟨usz_ws h (2 * i) _ (by omega) (by unfold off; congr 2; omega) e1 w1, usz_ws h (2 * i + 1) _ (by omega) (by unfold off; congr 2; omega) e2 w2⟩

/-- A `Vec` of the `Layout` has the address that `sideP` names. -/
theorem side_eq (h : HoldsAt d (fA 1896) ((layoutW hp0 L1).flatMap w)) {s n : Nat} {p : BitVec 64} (hs : s < 3) (hv : VecAt d (fA (1896 + 24 * s)) p n) : p = sideP s := by
  have hl : 3 * s + 1 < (layoutW hp0 L1).length := by rw [layoutW_length]; omega
  have hw : ∀ i < 9, layoutWord i < 2 ^ 64 := by decide +kernel
  have h1 := usz_ws h (3 * s + 1) (layoutWord (3 * s + 1)) hl (b := fA (1896 + 24 * s + 8)) (by rw [← fo (1896 + 24 * s) 8, ← fo 1896 (24 * s)]; unfold off; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega)
    (by unfold layoutWord; rw [List.getD_eq_getElem _ _ hl]) (hw _ (by omega))
  obtain ⟨cap, -, h2, -⟩ := hv
  rw [fo] at h2
  have := (ProverAsm.Bus.X64.wordAt_of_usizeAt h1).2.symm.trans (ProverAsm.Bus.X64.wordAt_of_usizeAt h2).2
  unfold sideP
  rw [this, BitVec.ofNat_toNat, BitVec.setWidth_eq]

end

#guard_axioms partsD
#guard_axioms cols_in
#guard_axioms owners_in

end ProverAsm.Witness.BusCut
