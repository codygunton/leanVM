module

public import ProverAsm.Whir.Rec.Zero.TermsHeld
public import ProverAsm.Whir.Rec.Commit.Steps
import ProverAsm.Whir.Rec.Weights.FoldKit
import ProverAsm.Heavy

/-!
# The rings' tables in held blocks, and what the cuts of the lift keep

- `EntryH`: an entry of the rings' tables with its blocks held. `entryH_of`, `EntryH.entry`: to and from `RingEntry`. `EntryH.keep`: it stays while the blocks keep their bytes.
- `zero_keep`, `more_keep`, `lanes_keep`, `vec_keep`: the parts of a cut over a stretch (`Mid`).
- `LiftBase.keep`: a stretch that leaves the lanes, the rings' tables, the terms and the transcript as they are goes from a cut of the lift to the next.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 Kraken.X64
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit
open ProverAsm.Model.Whir.StackOpen (Terms Ring)

@[expose] public section

/-- A `BitFold` at `x` of the weights `w`, its two blocks held. -/
structure FoldH (own : List (BitVec 64 × Nat)) (d : DataMem) (x : BitVec 64) (w : Array E) : Prop where
  tabs : VecH own d x (24 * 259) 8 (fun _ _ ↦ True) (List.replicate (w.size / 8) ())
  tabsAt : BytesAt d (pw d x) ((lookupTables w).flatMap E.toBytes)
  nibs : VecH own d (off x 24) 64 1 (fun _ _ ↦ True) (List.replicate (24 * (w.size / 8)) ())
  nibsAt : BytesAt d (pw d (off x 24)) (nibbleTables w)
  chunks : UsizeAt d (off x 48) (w.size / 8)

/-- **An entry of the rings' tables, its blocks held**: `RingEntry` with the addresses that its words name. -/
structure EntryH (own : List (BitVec 64 × Nat)) (T : Terms) (row : Array E) (r : Ring) (d : DataMem) (x : BitVec 64) : Prop where
  lo : VecH own d x 24 8 (EAt d) (eqTable ((r.point.take (min r.point.length T.laneVars)).take (lowHalf (min r.point.length T.laneVars)))).toList
  hi : VecH own d (off x 24) 24 8 (EAt d) (eqTable ((r.point.take (min r.point.length T.laneVars)).drop (lowHalf (min r.point.length T.laneVars)))).toList
  fold0 : FoldH own d (off x 48) (row.extract r.first (r.first + 128))
  fold1 : FoldH own d (off x 104) (row.extract (r.first + 128) (r.first + 192))
  offset : UsizeAt d (off x 160) r.xOffset
  len : UsizeAt d (off x 168) (2 ^ min r.point.length T.laneVars)

end

public section

theorem length_lookup (w : Array E) : ((lookupTables w).flatMap E.toBytes).length = 24 * 259 * (w.size / 8) := by
  have hE : ∀ y : E, y.toBytes.length = 24 := NativeProver.Transcript.length_toBytes
  rw [length_flatMap hE]
  have h1 : ∀ l : List Nat, (l.flatMap fun c ↦ ((List.range 256).map fun v ↦ (List.range 8).foldl (fun s b ↦ if v.testBit b then s + w.getD (8 * c + b) 0 else s) 0) ++ [0, 0, 0]).length = 259 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons c l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_append, List.length_map, List.length_range, List.length_cons]; simp only [List.length_cons, List.length_nil]; omega
  unfold lookupTables
  rw [h1, List.length_range, Nat.mul_assoc]

theorem length_nibble (w : Array E) : (nibbleTables w).length = 64 * (24 * (w.size / 8)) := by
  unfold nibbleTables
  have h1 : ∀ c o : Nat, ((List.range 2).flatMap fun h ↦ (List.range 32).map fun i ↦ (List.range 4).foldl (fun acc t ↦ if (i % 16).testBit t then acc ^^^ byteOf (w.getD (8 * c + 4 * h + t) 0) o else acc) 0).length = 64 := fun c o ↦ by
    rw [length_flatMap (n := 32) fun h ↦ by rw [List.length_map, List.length_range], List.length_range]
  rw [length_flatMap (n := 64 * 24) fun c ↦ by rw [length_flatMap (n := 64) fun o ↦ h1 c o, List.length_range], List.length_range, Nat.mul_assoc]

section
variable {own own' : List (BitVec 64 × Nat)} {d d' : DataMem} {x : BitVec 64} {w : Array E} {T : Terms} {row : Array E} {r : Ring}

theorem foldH_of (h : BitFoldAt d x w) (hb : ∀ b ∈ foldBlocks d x, b ∈ own) : FoldH own d x w := by
  obtain ⟨⟨p, h1, h1'⟩, ⟨q, h2, h2'⟩, h3⟩ := h
  have e1 := vecOf_ptr h1
  have e2 := vecOf_ptr h2
  rw [e1] at h1'
  rw [e2] at h2'
  exact ⟨vecH_of ⟨p, h1⟩ (fun b hx ↦ hb b (List.mem_append_left _ hx)) fun _ _ h ↦ h, h1', vecH_of ⟨q, h2⟩ (fun b hx ↦ hb b (List.mem_append_right _ hx)) fun _ _ h ↦ h, h2', h3⟩

theorem FoldH.keep (h : FoldH own d x w) (hs : OwnSame own d d') (he : Eqs d d' x 56) : FoldH own d' x w := by
  have hm := eqs_moves he
  obtain ⟨g1, e1⟩ := h.tabs.move (elem' := fun _ _ ↦ True) hs (hm.mono (by decide)) fun _ _ _ _ ↦ trivial
  obtain ⟨g2, e2⟩ := h.nibs.move (elem' := fun _ _ ↦ True) hs (hm.sub (o := 24) (k := 24) (by decide)) fun _ _ _ _ ↦ trivial
  refine ⟨g1, ?_, g2, ?_, hm.usizeOff (by decide) h.chunks⟩
  · rw [e1]
    exact (Eqs.ofOwn hs h.tabs.2).bytes (by rw [length_lookup, List.length_replicate]) h.tabsAt
  · rw [e2]
    exact (Eqs.ofOwn hs h.nibs.2).bytes (by rw [length_nibble, List.length_replicate]) h.nibsAt

theorem FoldH.at (h : FoldH own d x w) : BitFoldAt d x w := ⟨⟨_, h.tabs.1, h.tabsAt⟩, ⟨_, h.nibs.1, h.nibsAt⟩, h.chunks⟩

theorem entryH_of (h : RingEntry T row r d x) (hb : ∀ b ∈ entryBlocks d x, b ∈ own) : EntryH own T row r d x := by
  have hb' : ∀ b, b ∈ blkAt d x 24 ∨ b ∈ blkAt d (off x 24) 24 ∨ b ∈ foldBlocks d (off x 48) ∨ b ∈ foldBlocks d (off x 104) → b ∈ own := fun b hx ↦ hb b (by
    simp only [entryBlocks, List.mem_append]
    rcases hx with hx | hx | hx | hx
    · exact .inl (.inl (.inl hx))
    · exact .inl (.inl (.inr hx))
    · exact .inl (.inr hx)
    · exact .inr hx)
  exact ⟨vecH_of h.lo (fun b hx ↦ hb' b (.inl hx)) fun _ _ h ↦ h, vecH_of h.hi (fun b hx ↦ hb' b (.inr (.inl hx))) fun _ _ h ↦ h, foldH_of h.fold0 fun b hx ↦ hb' b (.inr (.inr (.inl hx))),
    foldH_of h.fold1 fun b hx ↦ hb' b (.inr (.inr (.inr hx))), h.offset, h.len⟩

theorem VecH_mono {α : Type} {s al : Nat} {elem : BitVec 64 → α → Prop} {xs : List α} (h : VecH own d x s al elem xs) (hs : ∀ b ∈ own, b ∈ own') : VecH own' d x s al elem xs := ⟨h.1, h.2.mono fun b hb _ _ ↦ hs b hb⟩
theorem FoldH.mono (h : FoldH own d x w) (hs : ∀ b ∈ own, b ∈ own') : FoldH own' d x w := ⟨VecH_mono h.tabs hs, h.tabsAt, VecH_mono h.nibs hs, h.nibsAt, h.chunks⟩
theorem EntryH.mono (h : EntryH own T row r d x) (hs : ∀ b ∈ own, b ∈ own') : EntryH own' T row r d x := ⟨VecH_mono h.lo hs, VecH_mono h.hi hs, h.fold0.mono hs, h.fold1.mono hs, h.offset, h.len⟩

theorem EntryH.entry (h : EntryH own T row r d x) : RingEntry T row r d x := ⟨⟨_, h.lo.1⟩, ⟨_, h.hi.1⟩, h.fold0.at, h.fold1.at, h.offset, h.len⟩

theorem EntryH.keep (h : EntryH own T row r d x) (hs : OwnSame own d d') (he : Eqs d d' x 176) : EntryH own T row r d' x := by
  have hm := eqs_moves he
  exact ⟨h.lo.move_es hs (hm.mono (by decide)), h.hi.move_es hs (hm.sub (o := 24) (k := 24) (by decide)), h.fold0.keep hs (he.sub (o := 48) (k := 56) (by decide)), h.fold1.keep hs (he.sub (o := 104) (k := 56) (by decide)),
    hm.usizeOff (by decide) h.offset, hm.usizeOff (by decide) h.len⟩

theorem blkAt_eqs {s : Nat} (h : Eqs d d' x 24) : blkAt d' x s = blkAt d x s := by
  have hm := eqs_moves h
  unfold blkAt
  rw [(hm.mono (k := 8) (by decide)).word, (hm.sub (o := 8) (k := 8) (by decide)).word]

theorem entryBlocks_eqs (h : Eqs d d' x 176) : entryBlocks d' x = entryBlocks d x := by
  have h1 : ∀ {o : Nat} (s : Nat), o + 24 ≤ 176 → blkAt d' (off x o) s = blkAt d (off x o) s := fun s ho ↦ blkAt_eqs (h.sub ho)
  unfold entryBlocks foldBlocks
  simp only [off_off]
  rw [h1 _ (by decide), h1 _ (by decide), h1 _ (by decide), h1 _ (by decide), h1 _ (by decide), blkAt_eqs (h.mono (by decide))]

end

section
variable {a : RecArgs} {m0 m m' : MachineData} {N q : Nat} {L : List (Nat × Nat)}

theorem clear_sub {o n o' n' : Nat} (h : clear L o n = true) (h1 : o ≤ o') (h2 : o' + n' ≤ o + n) : clear L o' n' = true := List.all_eq_true.mpr fun r hr ↦ by
  have := List.all_eq_true.mp h r hr
  simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢
  omega

theorem frBlk_same (h : FrSame m0 recFrame N L m.dmem m'.dmem) {o s : Nat} (hc : clear L o 24 = true) (ho : o + 24 ≤ N) : blkAt m'.dmem (fr m0 o) s = blkAt m.dmem (fr m0 o) s := blkAt_eqs (h.fr hc ho)

/-- **The lanes' blocks are the same** while the words that name them are. -/
theorem laneBlocks_same (h : FrSame m0 recFrame N L m.dmem m'.dmem) (hc : (clear L (q + 160) 24 && clear L (q + 184) 24 && clear L (q + 208) 24 && clear L 688 24) = true) (ho : q + 232 ≤ N) (h7 : 712 ≤ N) :
    laneBlocks m0 q m' = laneBlocks m0 q m := by
  simp only [Bool.and_eq_true] at hc
  unfold laneBlocks
  rw [frBlk_same h hc.1.1.1 (by omega), frBlk_same h hc.1.1.2 (by omega), frBlk_same h hc.1.2 (by omega), frBlk_same h hc.2 (by omega)]

/-- Three words in a row; two. -/
theorem frWords3 {o x y z : Nat} (h : FrWords m0 o [x, y, z] m) : FrWord m0 o x m ∧ FrWord m0 (o + 8) y m ∧ FrWord m0 (o + 16) z m :=
  ⟨h 0 (Nat.succ_pos _), h 1 (Nat.succ_lt_succ (Nat.succ_pos _)), h 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _)))⟩

theorem frWords2 {o x y : Nat} (h : FrWords m0 o [x, y] m) : FrWord m0 o x m ∧ FrWord m0 (o + 8) y m := ⟨h 0 (Nat.succ_pos _), h 1 (Nat.succ_lt_succ (Nat.succ_pos _))⟩

/-- The rings' buffer. -/
theorem rings_held {x : BitVec 64} (hw : FrWords m0 q [a.B.terms.rings.length, x.toNat] m) : Held (blkAt m.dmem (fr m0 q) 176) x (176 * a.B.terms.rings.length) ∧ BitVec.ofNat 64 (wordOf m.dmem (fr m0 (q + 8)) 8) = x := by
  have h0 : FrWord m0 q a.B.terms.rings.length m := hw 0 (Nat.succ_pos _)
  have h1 : FrWord m0 (q + 8) x.toNat m := hw 1 (Nat.succ_lt_succ (Nat.succ_pos _))
  have e : BitVec.ofNat 64 (wordOf m.dmem (fr m0 (q + 8)) 8) = x := by rw [h1.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨?_, e⟩
  by_cases hl : a.B.terms.rings.length = 0
  · exact .inl (by rw [hl])
  · refine .inr ⟨(x, 176 * a.B.terms.rings.length), ?_, rfl, Nat.le_refl _⟩
    unfold blkAt
    rw [h0.2, ite_eq_right hl, ← fr_off, e]
    exact List.mem_singleton_self _

/-- The blocks of `n` entries at `x`. -/
@[expose] def entriesBlocks (d : DataMem) (x : BitVec 64) (n : Nat) : List (BitVec 64 × Nat) := (List.range n).flatMap fun i ↦ entryBlocks d (off x (176 * i))

theorem flat_same {f g : Nat → List (BitVec 64 × Nat)} {n : Nat} (h : ∀ i < n, f i = g i) : (List.range n).flatMap f = (List.range n).flatMap g := by
  have : ∀ l : List Nat, (∀ i ∈ l, i < n) → l.flatMap f = l.flatMap g := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons i l ih =>
      intro hl
      rw [List.flatMap_cons, List.flatMap_cons, ih fun j hj ↦ hl j (List.mem_cons_of_mem _ hj), h i (hl i List.mem_cons_self)]
  exact this _ fun i hi ↦ List.mem_range.mp hi

theorem entry_eqs {d d' : DataMem} {x : BitVec 64} {n i : Nat} (h : Eqs d d' x (176 * n)) (hi : i < n) : Eqs d d' (off x (176 * i)) 176 := h.sub (by omega)

theorem entry_same {own : List (BitVec 64 × Nat)} {d d' : DataMem} {x : BitVec 64} (hs : OwnSame own d d') {n i : Nat} (hh : Held own x (176 * n)) (hi : i < n) : entryBlocks d' (off x (176 * i)) = entryBlocks d (off x (176 * i)) :=
  entryBlocks_eqs (entry_eqs (Eqs.ofOwn hs hh) hi)

theorem entriesBlocks_same {own : List (BitVec 64 × Nat)} {d d' : DataMem} {x : BitVec 64} (hs : OwnSame own d d') : ∀ {n : Nat}, Held own x (176 * n) → entriesBlocks d' x n = entriesBlocks d x n := by
  intro n hh
  exact flat_same fun i hi ↦ entry_same hs hh hi

/-- **The rings' blocks are the same** while the words in the frame and the buffer of the entries are. -/
theorem ringsBlocks_same (h : FrSame m0 recFrame N L m.dmem m'.dmem) (hc : clear L q 24 = true) (ho : q + 24 ≤ N) {x : BitVec 64} (hw : FrWords m0 q [a.B.terms.rings.length, x.toNat] m)
    (hs : OwnSame (blkAt m.dmem (fr m0 q) 176) m.dmem m'.dmem) : ringsBlocks a m0 q m' = ringsBlocks a m0 q m := by
  obtain ⟨hh, e⟩ := rings_held hw
  have hc8 : clear L (q + 8) = true := List.all_eq_true.mpr fun r hr ↦ by
    have := List.all_eq_true.mp hc r hr
    simp only [Bool.or_eq_true, Nat.ble_eq] at this ⊢
    omega
  have e' : wordOf m'.dmem (fr m0 (q + 8)) 8 = wordOf m.dmem (fr m0 (q + 8)) 8 := (h.fr (n := 8) hc8 (by omega)).word
  have u : ∀ d : MachineData, ringsBlocks a m0 q d = entriesBlocks d.dmem (BitVec.ofNat 64 (wordOf d.dmem (fr m0 (q + 8)) 8)) a.B.terms.rings.length ++ blkAt d.dmem (fr m0 q) 176 := fun _ ↦ rfl
  rw [u, u, frBlk_same h hc ho, e', e, entriesBlocks_same hs hh]

/-- **The rings' entries with their blocks**, all in `ringsBlocks`. -/
theorem entries_of {threads : Nat} {x : BitVec 64} (hw : FrWords m0 q [a.B.terms.rings.length, x.toNat] m) (hr : RingsAt a threads x m) {i : Nat} {r : Ring} (hi : a.B.terms.rings[i]? = some r) :
    EntryH (ringsBlocks a m0 q m) a.B.terms (lastRow a threads) r m.dmem (off x (176 * i)) := by
  obtain ⟨-, e⟩ := rings_held hw
  refine entryH_of (hr.2.2 i r hi) fun b hb ↦ List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1, ?_⟩)
  rw [e]
  exact hb

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' σ2 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs}
  {m0 m m' : MachineData} {lines l2 : Nat → BitVec 64 × Nat} {pb : PsBufs} {sp : Sponge} {threads q : Nat} {X X' own2 own' : List (BitVec 64 × Nat)} {L : List (Nat × Nat)}

/-- The words of the frame that all cuts of level `0` name from the projection on. -/
@[expose] def baseClear (L : List (Nat × Nat)) : Bool := [216, 368, 536, 544, 736, 2064, 2072, 2080, 2648, 7824, 72, 8, 160, 680, 928].all fun o ↦ clear L o

/-- The words of the frame that the cuts of the lift name: those of `ZeroBase` and `LanesBase`, the lanes at 1168, the rings' tables at `q`, two sizes. -/
@[expose] def liftClear (q : Nat) (L : List (Nat × Nat)) : Bool :=
  [216, 368, 536, 544, 736, 2064, 2072, 2080, 2648, 7824, 72, 8, 160, 680, 928, 336, 208].all (fun o ↦ clear L o) && clear L 688 24 && clear L 1168 248 && clear L q 24

omit [Host] in
/-- What `liftClear` gives. -/
theorem liftClear_parts (hc : liftClear q L = true) : (∀ o ∈ [216, 368, 536, 544, 736, 2064, 2072, 2080, 2648, 7824, 72, 8, 160, 680, 928, 336, 208], clear L o = true) ∧ clear L 688 24 = true ∧ clear L 1168 248 = true ∧ clear L q 24 = true := by
  simp only [liftClear, Bool.and_eq_true, List.all_eq_true] at hc
  exact ⟨hc.1.1.1, hc.1.1.2, hc.1.2, hc.2⟩

/-- **A `Vec` of field elements with its words in the frame** stays. -/
theorem vec_keep (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem own2 recFrame σ2 l2 own' L m') {o : Nat} {xs : List E} (h : ∃ p, VecEAt m.dmem (fr m0 o) p xs) (hc : clear L o 24 = true) (ho : o + 24 ≤ frN)
    (hbs : ∀ b ∈ blkAt m.dmem (fr m0 o) 24, b ∈ own2) : ∃ p, VecEAt m'.dmem (fr m0 o) p xs := by
  obtain ⟨p, hv, he⟩ := h
  obtain ⟨cap, v0, v8, v16, v1, v2, v3, v4⟩ := id hv
  refine ⟨p, (hM.frame.fr hc ho).vec hv, (Eqs.ofOwn hM.same ?_).es he⟩
  by_cases h0 : cap = 0
  · exact .inl (by omega)
  · refine .inr ⟨(p, 24 * cap), hbs _ ?_, rfl, Nat.mul_le_mul_left _ v1⟩
    unfold blkAt
    rw [usize_word v0, ite_eq_right h0, usize_word v8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    exact List.mem_singleton_self _

/-- **Three words of the frame in a row** stay. -/
theorem words_keep (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem own2 recFrame σ2 l2 own' L m') {o x y z : Nat} (h : FrWords m0 o [x, y, z] m) (hc : clear L o 24 = true) (ho : o + 24 ≤ frN) : FrWords m0 o [x, y, z] m' := fun i hi ↦ by
  have hi3 : i < 3 := hi
  exact hM.frame.frWord (h i hi) (clear_sub hc (by omega) (by omega)) (by omega)

/-- **The lanes' blocks are the same.** -/
theorem lanes_same (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem own2 recFrame σ2 l2 own' L m') (hc : liftClear q L = true) : laneBlocks m0 1168 m' = laneBlocks m0 1168 m := by
  obtain ⟨-, c2, c3, -⟩ := liftClear_parts hc
  exact laneBlocks_same hM.frame (by
    simp only [Bool.and_eq_true]
    exact ⟨⟨⟨clear_sub c3 (by decide) (by decide), clear_sub c3 (by decide) (by decide)⟩, clear_sub c3 (by decide) (by decide)⟩, c2⟩) (by decide) (by decide)

/-- **What all cuts share** stays over a stretch that leaves its words, with other blocks held. -/
theorem zero_keep0 {ps : ProverAsm.Model.Transcript.ProverState} (hb : ZeroBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp X ps m) (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem own2 recFrame σ2 l2 own' L m')
    (how : own' = X' ++ (stayBlocks a m0.dmem ++ pb.blocks)) (h2 : ∀ b ∈ stayBlocks a m0.dmem ++ pb.blocks, b ∈ own2) (c1 : baseClear L = true) : ZeroBase rt S σ T pool wp tb cell sc a m0 σ2 l2 pb sp X' ps m' := by
  have c1 := List.all_eq_true.mp c1
  have wd : ∀ {o v : Nat}, FrWord m0 o v m → o ∈ [216, 368, 536, 544, 736, 2064, 2072, 2080, 2648, 7824, 72, 8, 160, 680, 928] → o + 8 ≤ frN → FrWord m0 o v m' := fun hw ho h8 ↦ hM.frame.frWord hw (c1 _ ho) h8
  refine ⟨how ▸ hM.kept, hb.same.trans (hM.same.sub fun b hb ↦ h2 b (List.mem_append_left _ hb)), fun w hw ↦ wd (hb.words w hw) (by revert w; simp [zeroWords1]) (by revert w; simp [zeroWords1]), wd hb.tag (by decide) (by decide), hb.holds, ?_⟩
  exact Eqs.proverState (Eqs.ofOwn hM.held (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) hM.same (fun b hb ↦ h2 b (List.mem_append_right _ hb)) hb.state

theorem more_keep0 (h : ∀ w ∈ zeroWords2 a tb, FrWord m0 w.1 w.2 m) (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem own2 recFrame σ2 l2 own' L m') (c1 : baseClear L = true) :
    ∀ w ∈ zeroWords2 a tb, FrWord m0 w.1 w.2 m' := fun w hw ↦
  hM.frame.frWord (h w hw) (List.all_eq_true.mp c1 _ (by revert w; simp [zeroWords2])) (by revert w; simp [zeroWords2])

omit [Host] in
theorem liftClear_base (hc : liftClear q L = true) : baseClear L = true := List.all_eq_true.mpr fun o ho ↦ (liftClear_parts hc).1 o (by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho ⊢
  omega)

/-- The same over a stretch that also leaves what the lift names. -/
theorem zero_keep {ps : ProverAsm.Model.Transcript.ProverState} (hb : ZeroBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp X ps m) (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem own2 recFrame σ2 l2 own' L m')
    (how : own' = X' ++ (stayBlocks a m0.dmem ++ pb.blocks)) (h2 : ∀ b ∈ stayBlocks a m0.dmem ++ pb.blocks, b ∈ own2) (hc : liftClear q L = true) : ZeroBase rt S σ T pool wp tb cell sc a m0 σ2 l2 pb sp X' ps m' := zero_keep0 hb hM how h2 (liftClear_base hc)

theorem more_keep (h : ∀ w ∈ zeroWords2 a tb, FrWord m0 w.1 w.2 m) (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem own2 recFrame σ2 l2 own' L m') (hc : liftClear q L = true) :
    ∀ w ∈ zeroWords2 a tb, FrWord m0 w.1 w.2 m' := more_keep0 h hM (liftClear_base hc)

/-- **The lanes and the second copy of the challenges** stay. -/
theorem lanes_keep {lr : ProverAsm.Model.Whir.Induce.LaneRounds} {xs : List E} {v : Nat} (h : LanesAt a m0 1168 lr m) (hr : ∃ p, VecEAt m.dmem (fr m0 688) p xs ∧ FrWord m0 688 v m)
    (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem own2 recFrame σ2 l2 own' L m') (h2 : ∀ b ∈ laneBlocks m0 1168 m, b ∈ own2) (hc : liftClear q L = true) :
    LanesAt a m0 1168 lr m' ∧ ∃ p, VecEAt m'.dmem (fr m0 688) p xs ∧ FrWord m0 688 v m' := by
  obtain ⟨-, c2, c3, -⟩ := liftClear_parts hc
  have hfrN : frN = 7832 := rfl
  have lw : ∀ {o v : Nat}, FrWord m0 o v m → 1168 ≤ o → o + 8 ≤ 1416 → FrWord m0 o v m' := fun hw h1 h2 ↦ hM.frame.frWord hw (clear_sub c3 h1 h2) (by omega)
  have lm : ∀ {p : BitVec 64} {o n : Nat}, Moves m0.dmem m.dmem p (fr m0 o) n → 1168 ≤ o → o + n ≤ 1416 → Moves m0.dmem m'.dmem p (fr m0 o) n := fun hw h1 h2 i hi ↦ (hM.frame.fr (clear_sub c3 h1 h2) (by omega) i hi).trans (hw i hi)
  have lb : ∀ {o : Nat}, o = 1168 + 160 ∨ o = 1168 + 184 ∨ o = 1168 + 208 ∨ o = 688 → ∀ b ∈ blkAt m.dmem (fr m0 o) 24, b ∈ own2 := fun ho b hb ↦ h2 b (by
    simp only [laneBlocks, List.mem_append]
    rcases ho with rfl | rfl | rfl | rfl
    · exact .inl (.inl (.inl hb))
    · exact .inl (.inl (.inr hb))
    · exact .inl (.inr hb)
    · exact .inr hb)
  refine ⟨⟨lm h.stack (by decide) (by decide), lm h.terms (by decide) (by decide), vec_keep hM h.rowsA (clear_sub c3 (by decide) (by decide)) (by decide) (lb (.inl rfl)),
    vec_keep hM h.rowsP (clear_sub c3 (by decide) (by decide)) (by decide) (lb (.inr (.inl rfl))), vec_keep hM h.rs (clear_sub c3 (by decide) (by decide)) (by decide) (lb (.inr (.inr (.inl rfl)))),
    lw h.block (by decide) (by decide), lw h.nTerms (by decide) (by decide)⟩, ?_⟩
  obtain ⟨p, hv, hw⟩ := hr
  exact (vec_keep hM ⟨p, hv⟩ c2 (by decide) (lb (.inr (.inr (.inr rfl))))).imp fun p h ↦ ⟨h, hM.frame.frWord hw (clear_sub c2 (by decide) (by decide)) (by decide)⟩

/-- **From a cut of the lift to the next**, over a stretch that keeps the lanes, the rings' tables, the terms and the transcript. -/
theorem LiftBase.keep (h : LiftBase rt S σ T pool wp tb cell sc a m0 σ' lines pb sp threads q X m) (hM : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem own2 recFrame σ2 l2 own' L m')
    (how : own' = X' ++ ringsBlocks a m0 q m ++ laneBlocks m0 1168 m ++ (stayBlocks a m0.dmem ++ pb.blocks)) (h2 : ∀ b ∈ ringsBlocks a m0 q m ++ laneBlocks m0 1168 m ++ (stayBlocks a m0.dmem ++ pb.blocks), b ∈ own2)
    (hc : liftClear q L = true) (hq : q + 24 ≤ frN) (r13 : reg m' .r13 = tb + addrOf inTaskDtpoffLabel) : LiftBase rt S σ T pool wp tb cell sc a m0 σ2 l2 pb sp threads q X' m' := by
  obtain ⟨c1, -, -, c4⟩ := liftClear_parts hc
  obtain ⟨x, hx, hxr⟩ := h.rings
  have m1 : ∀ b ∈ ringsBlocks a m0 q m, b ∈ own2 := fun b hb ↦ h2 b (List.mem_append_left _ (List.mem_append_left _ hb))
  have e1 : ringsBlocks a m0 q m' = ringsBlocks a m0 q m := ringsBlocks_same hM.frame c4 hq hx (hM.same.sub fun b hb ↦ m1 b (List.mem_append_right _ hb))
  obtain ⟨l1, l3⟩ := lanes_keep h.lanes h.rs hM (fun b hb ↦ h2 b (List.mem_append_left _ (List.mem_append_right _ hb))) hc
  refine {
    base := zero_keep h.base hM (by rw [how, e1, lanes_same hM hc]) (fun b hb ↦ h2 b (List.mem_append_right _ hb)) hc
    more := more_keep h.more hM hc
    lanes := l1
    rs := l3
    r13 := r13
    rings := ?_
    size := hM.frame.frWord h.size (c1 _ (by decide)) (by decide)
    vars := hM.frame.frWord h.vars (c1 _ (by decide)) (by decide)
  }
  refine ⟨x, fun i hi ↦ ?_, hxr.1, hxr.2.1, fun i r hi ↦ ?_⟩
  · have hi2 : i < 2 := hi
    exact hM.frame.frWord (hx i hi) (clear_sub c4 (by omega) (by omega)) (by omega)
  · refine ((entries_of hx hxr hi).keep (hM.same.sub m1) ?_).entry
    have hl := (List.getElem?_eq_some_iff.mp hi).1
    exact (Eqs.ofOwn (hM.same.sub fun b hb ↦ m1 b (List.mem_append_right _ hb)) (rings_held hx).1).sub (by omega)

end

#guard_axioms LiftBase.keep

end

end ProverAsm.Whir.Rec.Zero
