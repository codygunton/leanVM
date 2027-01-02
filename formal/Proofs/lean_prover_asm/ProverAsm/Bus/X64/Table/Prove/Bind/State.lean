module

public import ProverAsm.Bus.X64.Table.Prove.Step
public import ProverAsm.Bus.X64.Table.Prove.Sizes
public import ProverAsm.Bus.X64.Table.Prove.RoundKeep
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# The loop that binds the challenge (3499 to 4697): the state inside a turn

- `Held`: what the loop keeps while it works at table `i`, which is the model's `T` with a state of `n` rows at the moment. `BindCut.held`, `Held.next`, `Held.last`: from the head of the loop, and back to it or to its end.
- `Touch`: a step that writes the frame, the record of table `i` and its state's block. `Held.touch`: `Held` goes across it, with the new table.
- `Entry.active`: a table of the round has a state.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- Table `i` of the round, its message taken. -/
abbrev tabOf (a : TableArgs) (r i : Nat) (d : Driver) : Table := (roundMsg a.zeta (varAt a r) d).2.1.getD i default

/-- The rows of the tables' states while the loop is at table `i`, whose state has `n`. -/
def rowsNow (a : TableArgs) (r i n t : Nat) : Nat := if t < i then rowsAt a (r + 1) else if t = i then n else rowsAt a r

/-- The record of table `i`. -/
abbrev recOf (P : Ptrs) (i : Nat) : BitVec 64 := off P.tables (tableBytes * i)

/-- The blocks of table `i`. -/
abbrev bufOf (P : Ptrs) (i : Nat) : TableBufs := P.bufs.getD i default

/-- **What the loop keeps at table `i`**, which is `T` now, its state of `n` rows. -/
structure Held [Kraken.Labels] (c : TCall) (r i n : Nat) (T : Table) (σ' : RtState) (lines : Nat → BitVec 64 × Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr)
    (m : MachineData) : Prop where
  lt : i < 6
  run : transcriptRun (drawnAt c.a r) c.a.ps.sponge = some ((d, rk), sp, bytes)
  rounds : Rounds c σ' lines P sp bytes pv (rowsNow c.a r i n) ((boundTo c.a r i d rk).set i T) (shrinkEqHigh d.eqr) (d.chi.set (varAt c.a r) rk) m
  words : RoundWords c r m
  drawn : Drawn c r d rk m
  bind : BindWords c r m
  factor : KarAt m.dmem (tf c.m0 1376) (tf c.m0 1760) (tf c.m0 1728) (1 + c.a.zeta.getD (varAt c.a r) 0 + rk)

/-- The registers of the loop. -/
structure Regs (i : Nat) (P : Ptrs) (m : MachineData) : Prop where
  r14 : reg m .r14 = 10293942005418276#64
  r15 : reg m .r15 = recOf P i
  r12 : reg m .r12 = off P.tables (tableBytes * 6)

/-- A byte of table `i`'s record or of its state. -/
def TabByte (P : Ptrs) (i : Nat) (q : BitVec 64) : Prop := InRange (recOf P i) tableBytes q ∨ ∃ v, (bufOf P i).state = some v ∧ InRange v.1 (192 * v.2) q

/-- **What a step leaves** that writes the ranges `L` of the frame and table `i`. -/
structure Touch (c : TCall) (L : List (Nat × Nat)) (P : Ptrs) (pv : VecHdr) (i : Nat) (m m' : MachineData) : Prop where
  rbp : reg m' .rbp = reg m .rbp
  frame : FrSame c.m0 L m.dmem m'.dmem
  blocks : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, ∀ q, InRange b.1 b.2 q → ¬ TabByte P i q → m'.dmem.get? q = m.dmem.get? q
  own : ∀ q, InRegions (ownWrites c) q → m'.dmem.get? q = m.dmem.get? q

/-- The words of `Held` that are in one range of eight bytes each. -/
def heldWords : List Nat := [152, 536, 680, 1944, 1928, 2240, 2208, 2176, 544, 896]

/-- The step's ranges `L` are clear of what `Held` has in the frame. -/
def heldClear (L : List (Nat × Nat)) : Bool :=
  clearAll L [632, 440, 1936] && clearAll L [1344, 1352, 1360, 1280, 1288, 312, 1264, 1904] && clearAll L [88, 1912, 1920] && clearAll L [1712, 672] && clearAll L [1296] && clearAll L [152, 536, 680, 1944, 1928] &&
    clearAll L [2240, 2208, 2176, 544, 896] && rangesClear L drawnRanges && rangesClear L [(1376, 16), (1760, 16), (1728, 16)]

end

public section

section
variable {c : TCall} {L L' : List (Nat × Nat)} {P : Ptrs} {pv : VecHdr} {i : Nat} {m m' m'' : MachineData} {bs : List (BitVec 64 × Nat)}

theorem Touch.trans (h : Touch c L P pv i m m') (h' : Touch c L' P pv i m' m'') : Touch c (L ++ L') P pv i m m'' :=
  ⟨h'.rbp.trans h.rbp, h.frame.trans h'.frame, fun b hb q hq hn ↦ (h'.blocks b hb q hq hn).trans (h.blocks b hb q hq hn), fun q hq ↦ (h'.own q hq).trans (h.own q hq)⟩

theorem Touch.of_stay (s : Stay c L bs m m') (hb : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, b ∈ bs) : Touch c L P pv i m m' :=
  ⟨s.rbp, s.frame, fun b hx q hq _ ↦ s.blocks b (hb b hx) q hq, s.own⟩

theorem _root_.ProverAsm.Bus.X64.Table.Prove.BindWords.stay {r : Nat} (h : BindWords c r m) (s : StayW c (ownWrites c) L bs m m') (hc : clearAll L [2240, 2208, 2176, 544, 896] = true) : BindWords c r m' :=
  ⟨⟨s.word hc (by decide) h.blocks.1, s.word hc (by decide) h.blocks.2⟩, s.word hc (by decide) h.next, s.word hc (by decide) h.lack, s.word hc (by decide) h.bytes⟩

/-! ## The list of the tables -/

theorem boundTo_length {a : TableArgs} {r i : Nat} {d : Driver} {rk : E} (h6 : (roundMsg a.zeta (varAt a r) d).2.1.length = 6) : (boundTo a r i d rk).length = 6 := by
  unfold boundTo
  rw [List.length_append, List.length_map, List.length_take, List.length_drop]
  omega

theorem boundTo_get {a : TableArgs} {r i : Nat} {d : Driver} {rk : E} (h6 : (roundMsg a.zeta (varAt a r) d).2.1.length = 6) (hi : i < 6) {t : Nat} (ht : t < (boundTo a r i d rk).length) :
    (boundTo a r i d rk)[t] = if t < i then bindAll a.zeta (varAt a r) rk (shrinkEqHigh d.eqr) (tabOf a r t d) else tabOf a r t d := by
  have ht6 : t < 6 := by rwa [boundTo_length h6] at ht
  have e : ∀ h : t < (roundMsg a.zeta (varAt a r) d).2.1.length, (roundMsg a.zeta (varAt a r) d).2.1[t] = tabOf a r t d := fun h ↦ List.getElem_eq_getD _
  simp only [boundTo, List.getElem_append]
  simp only [List.length_map, List.length_take, List.getElem_map, List.getElem_take, List.getElem_drop]
  split <;> rename_i h
  · rw [ite_eq_left (by omega), e]
  · rw [ite_eq_right (by omega)]
    simp only [show i + (t - min i (roundMsg a.zeta (varAt a r) d).2.1.length) = t by omega, e]

theorem boundTo_set {a : TableArgs} {r i : Nat} {d : Driver} {rk : E} (h6 : (roundMsg a.zeta (varAt a r) d).2.1.length = 6) (hi : i < 6) : (boundTo a r i d rk).set i (tabOf a r i d) = boundTo a r i d rk := by
  refine List.ext_getElem (by rw [List.length_set]) fun t h1 h2 ↦ ?_
  rw [List.getElem_set]
  split
  · subst_vars
    rw [boundTo_get h6 hi, ite_eq_right (Nat.lt_irrefl _)]
  · rfl

theorem boundTo_succ {a : TableArgs} {r i : Nat} {d : Driver} {rk : E} (h6 : (roundMsg a.zeta (varAt a r) d).2.1.length = 6) (hi : i < 6) :
    (boundTo a r i d rk).set i (bindAll a.zeta (varAt a r) rk (shrinkEqHigh d.eqr) (tabOf a r i d)) = boundTo a r (i + 1) d rk := by
  refine List.ext_getElem (by rw [List.length_set, boundTo_length h6, boundTo_length h6]) fun t h1 h2 ↦ ?_
  rw [List.length_set, boundTo_length h6] at h1
  have g : (boundTo a r (i + 1) d rk)[t] = if t < i + 1 then bindAll a.zeta (varAt a r) rk (shrinkEqHigh d.eqr) (tabOf a r t d) else tabOf a r t d := by
    rcases Nat.lt_or_ge (i + 1) 6 with h | h
    · exact boundTo_get h6 h h2
    · rw [ite_eq_left (by omega)]
      unfold boundTo
      have hl : (roundMsg a.zeta (varAt a r) d).2.1.length ≤ i + 1 := by omega
      simp only [List.take_of_length_le hl, List.drop_of_length_le hl, List.append_nil, List.getElem_map]
      exact congrArg _ (List.getElem_eq_getD _)
  rw [List.getElem_set, g]
  split
  · subst_vars
    rw [ite_eq_left (Nat.lt_succ_self _)]
  · rw [boundTo_get h6 hi]
    rename_i hne
    by_cases h : t < i
    · rw [ite_eq_left h, ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right (by omega)]

theorem boundTo_all {a : TableArgs} {r : Nat} {d : Driver} {rk : E} (h6 : (roundMsg a.zeta (varAt a r) d).2.1.length = 6) : boundTo a r 6 d rk = (nextDriver a.zeta (varAt a r) d rk).tables := by
  unfold boundTo
  rw [List.take_of_length_le h6.le, List.drop_of_length_le h6.le, List.append_nil]
  rfl

theorem tables_rows {dm : DataMem} {p : BitVec 64} {a : TableArgs} {bufs : List TableBufs} {rows rows' : Nat → Nat} {ts : List Table} (h : TablesAt dm p a bufs rows ts) (he : ∀ i < ts.length, rows i = rows' i) :
    TablesAt dm p a bufs rows' ts := ⟨h.1, fun i hi ↦ he i hi ▸ h.2 i hi⟩

end

section
variable [Host] {c : TCall} {r i n n' : Nat} {T T' : Table} {σ' σ'' : RtState} {lines lines' : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr} {m m' : MachineData}
  {L : List (Nat × Nat)}

/-- **From the head of the loop.** -/
theorem _root_.ProverAsm.Bus.X64.Table.Prove.BindCut.held (he : Entry c) (h : BindCut c r i σ' lines P d rk sp bytes pv m) : Held c r i (rowsAt c.a r) (tabOf c.a r i d) σ' lines P d rk sp bytes pv m ∧ Regs i P m := by
  have h6 := (he.drawn_sizes h.words.lt h.run).2.1
  have R := h.rounds
  refine ⟨⟨h.lt, h.run, ⟨R.body, R.words0, R.words1, R.words2, ?_, R.eqr, R.chi⟩, h.words, h.drawn, h.bind, h.factor⟩, h.r14, h.r15, h.r12⟩
  rw [boundTo_set h6 h.lt]
  refine tables_rows R.tables fun t _ ↦ ?_
  unfold rowsNow
  split
  · rfl
  · split <;> rfl

/-- **The table is bound**: the head of the loop at the next table. -/
theorem Held.next (he : Entry c) (h : Held c r i (rowsAt c.a (r + 1)) (bindAll c.a.zeta (varAt c.a r) rk (shrinkEqHigh d.eqr) (tabOf c.a r i d)) σ' lines P d rk sp bytes pv m) (hi : i + 1 < 6) (g : Regs (i + 1) P m) :
    BindCut c r (i + 1) σ' lines P d rk sp bytes pv m := by
  have h6 := (he.drawn_sizes h.words.lt h.run).2.1
  have R := h.rounds
  have ht := R.tables
  rw [boundTo_succ h6 h.lt] at ht
  refine ⟨hi, h.run, ⟨R.body, R.words0, R.words1, R.words2, tables_rows ht fun t _ ↦ ?_, R.eqr, R.chi⟩, h.words, h.drawn, h.bind, g.r14, g.r15, g.r12, h.factor⟩
  unfold rowsNow
  rcases Nat.lt_trichotomy t i with h1 | h1 | h1
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_left h1, ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **The last table is bound.** -/
theorem Held.last (he : Entry c) (h : Held c r i (rowsAt c.a (r + 1)) (bindAll c.a.zeta (varAt c.a r) rk (shrinkEqHigh d.eqr) (tabOf c.a r i d)) σ' lines P d rk sp bytes pv m) (hi : ¬ i + 1 < 6) :
    BoundCut c r σ' lines P d rk sp bytes pv m := by
  have h6 := (he.drawn_sizes h.words.lt h.run).2.1
  have R := h.rounds
  have ht := R.tables
  have hi5 : i + 1 = 6 := by have := h.lt; omega
  rw [boundTo_succ h6 h.lt, hi5, boundTo_all h6] at ht
  refine ⟨h.words.lt, h.run, ⟨R.body, R.words0, R.words1, R.words2, tables_rows ht fun t htl ↦ ?_, R.eqr, R.chi⟩, h.words.round, h.drawn⟩
  have : t < 6 := by rwa [← boundTo_all h6, boundTo_length h6] at htl
  unfold rowsNow
  rcases Nat.lt_or_ge t i with h1 | h1
  · rw [ite_eq_left h1]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]

theorem Held.keptC (H : HomeC c) (h : Held c r i n T σ' lines P d rk sp bytes pv m) : KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) m := h.rounds.body.keptC H

/-- The table in its place. -/
theorem Held.table (he : Entry c) (h : Held c r i n T σ' lines P d rk sp bytes pv m) : TableAt m.dmem (recOf P i) (bufOf P i) (c.a.bufs.getD i default).slice n T ∧ P.bufs.length = 6 := by
  have h6 := (he.drawn_sizes h.words.lt h.run).2.1
  have hl : ((boundTo c.a r i d rk).set i T).length = 6 := by rw [List.length_set, boundTo_length h6]
  obtain ⟨h1, h2⟩ := h.rounds.tables
  have := h2 i (by rw [hl]; exact h.lt)
  rw [List.getElem_set_self] at this
  rw [show rowsNow c.a r i n i = n from (ite_eq_right (Nat.lt_irrefl i)).trans (ite_eq_left rfl)] at this
  exact ⟨this, h1.trans hl⟩

omit [Host] in
theorem tables_mem : (P.tables, 6 * tableBytes) ∈ P.blocks c.a.n ++ pv.block 1 := List.mem_append_left _ (List.mem_append_left _ (.head _))

omit [Host] in
theorem bufs_mem {t : Nat} (ht : t < P.bufs.length) {b : BitVec 64 × Nat} (hb : b ∈ (bufOf P t).blocks) : b ∈ P.blocks c.a.n ++ pv.block 1 := by
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, ?_, hb⟩)))
  rw [bufOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
  exact List.getElem_mem _

omit [Host] in
/-- The state's block. -/
theorem state_mem {v : BitVec 64 × Nat} (hv : (bufOf P i).state = some v) (h0 : 0 < v.2) : (v.1, 192 * v.2) ∈ (bufOf P i).blocks := by
  refine List.mem_filter.mpr ⟨List.mem_append_right _ (List.mem_map.mpr ⟨v, Option.mem_toList.mpr hv, rfl⟩), ?_⟩
  simp only [decide_eq_true_eq]
  omega

omit [Host] in
/-- The lists of `P.bufs` have no block twice. -/
theorem bufs_apart (hn : (P.bufs.flatMap TableBufs.blocks).Nodup) {t : Nat} (ht : t < P.bufs.length) (hi : i < P.bufs.length) (hne : t ≠ i) {b : BitVec 64 × Nat} (hb : b ∈ (bufOf P t).blocks) :
    b ∉ (bufOf P i).blocks := fun hx ↦ by
  have hp := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hn).2
  have e : ∀ (j : Nat) (hj : j < P.bufs.length), bufOf P j = P.bufs[j] := fun j hj ↦ (List.getElem_eq_getD _).symm
  rw [e t ht] at hb
  rw [e i hi] at hx
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hp t i ht hi h hb hx
  · exact hp i t hi ht h hx hb

/-- **`Held` across a step that writes table `i`.** `hT` is the table after it. -/
theorem Held.touch (he : Entry c) (H : HomeC c) (h : Held c r i n T σ' lines P d rk sp bytes pv m) (s : Touch c L P pv i m m') (hk : KeptC c (depth c.m0) σ'' lines' (P.blocks c.a.n ++ pv.block 1) m')
    (k0 : KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) m) (hT : TableAt m'.dmem (recOf P i) (bufOf P i) (c.a.bufs.getD i default).slice n' T') (hc : heldClear L = true := by decide) :
    Held c r i n' T' σ'' lines' P d rk sp bytes pv m' := by
  simp only [heldClear, Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩ := hc
  obtain ⟨hz, h6, hch⟩ := he.drawn_sizes h.words.lt h.run
  obtain ⟨hold, hbl⟩ := h.table he
  have hlen : ((boundTo c.a r i d rk).set i T).length = 6 := by rw [List.length_set, boundTo_length h6]
  have hi := h.lt
  have hnd := own_nodup k0
  have hnP : (P.blocks c.a.n).Nodup := (List.nodup_append.mp hnd).1
  have hnT : (P.bufs.flatMap TableBufs.blocks).Nodup := (List.nodup_cons.mp (List.nodup_append.mp hnP).1).2
  have hw := (own_live k0 (tables_mem (c := c) (P := P) (pv := pv))).2.1
  unfold NoWrap at hw
  simp only [tableBytes] at hw
  have hrec : (recOf P i).toNat = P.tables.toNat + 224 * i := toNat_add_ofNat _ _ (by simp only [tableBytes]; omega)
  have hin : ∀ q, InRange (recOf P i) tableBytes q → InRange P.tables (6 * tableBytes) q := fun q hq ↦ by
    rw [inRange_iff (by rw [hrec]; simp only [tableBytes]; omega), hrec] at hq
    refine (inRange_iff (by simp only [tableBytes]; omega)).mpr ?_
    simp only [tableBytes] at hq ⊢
    omega
  -- A block that is neither the records' nor the state's is as it was.
  have keep : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, b ≠ (P.tables, 6 * tableBytes) → (∀ v, (bufOf P i).state = some v → b ≠ (v.1, 192 * v.2)) → Same m.dmem m'.dmem b.1 b.2 := fun b hb h1 h2 ↦ Same.of_range fun q hq ↦
    s.blocks b hb q hq fun hx ↦ by
      rcases hx with hx | ⟨v, hv, hx⟩
      · exact h1 (own_eq k0 hb tables_mem hq (hin q hx))
      · have h0 : 0 < v.2 := by have := Nat.lt_of_le_of_lt (Nat.zero_le _) hx; omega
        exact h2 v hv (own_eq k0 hb (bufs_mem (hbl.symm ▸ hi) (state_mem hv h0)) hq hx)
  have h0v : ∀ b ∈ P.blocks c.a.n ++ pv.block 1, 0 < b.2 := fun b hb ↦ (own_live k0 hb).2.2.2.2.1
  -- The blocks behind the tables'.
  have tail : ∀ b, (b ∈ [(P.eqr.1, 24 * P.eqr.2), (P.chi, 24 * c.a.n)].filter fun r ↦ 0 < r.2) ∨ b ∈ pv.block 1 → Same m.dmem m'.dmem b.1 b.2 := fun b hb ↦ by
    have hm : b ∈ P.blocks c.a.n ++ pv.block 1 := hb.elim (fun h ↦ List.mem_append_left _ (List.mem_append_right _ h)) (List.mem_append_right _)
    have hd : b ∉ P.tabs := fun hx ↦ hb.elim (fun h ↦ (List.nodup_append.mp hnP).2.2 _ hx _ h rfl) fun h ↦ (List.nodup_append.mp hnd).2.2 _ (List.mem_append_left _ hx) _ h rfl
    refine keep b hm (fun e ↦ hd (e ▸ .head _)) fun v hv e ↦ hd ?_
    have h0 : 0 < v.2 := by have := h0v b hm; rw [e] at this; simp only at this; omega
    rw [e]
    have hmem := state_mem hv h0
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨_, ?_, hmem⟩)
    rw [bufOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hbl.symm ▸ hi)]
    exact List.getElem_mem _
  have sP : Stay c L (pv.block 1) m m' := ⟨s.rbp, s.frame, fun b hb q hq ↦ by
    have := tail b (.inr hb) (q - b.1).toNat hq
    rwa [eq_add_off] at this, s.own⟩
  have R := h.rounds
  have hB := R.body.stay he H sP hk fun _ hb ↦ hb
  have two : ∀ b ∈ [(P.eqr.1, 24 * P.eqr.2), (P.chi, 24 * c.a.n)], Same m.dmem m'.dmem b.1 b.2 := fun b hb ↦ same_filter (l := [(P.eqr.1, 24 * P.eqr.2), (P.chi, 24 * c.a.n)]) (fun b hx ↦ tail b (.inl hx)) hb
  have F := fun {o k : Nat} (hr : (o, k) ∈ [(1376, 16), (1760, 16), (1728, 16)]) ↦ sP.same c9 hr
  refine ⟨hi, h.run, ⟨hB, R.words0.stay sP c1, R.words1.stay sP c2, R.words2.stay sP c3 c4, ?_, ?_, ?_⟩, h.words.stay sP c6, h.drawn.stay sP c8, h.bind.stay sP c7,
    kar_keep h.factor (F (by decide)) (F (by decide)) (F (by decide))⟩
  · refine ⟨by rw [List.length_set, hbl, boundTo_length h6], fun t ht ↦ ?_⟩
    rw [List.length_set, boundTo_length h6] at ht
    rw [List.getElem_set]
    split
    · obtain rfl : i = t := by assumption
      rw [show rowsNow c.a r i n' i = n' from (ite_eq_right (Nat.lt_irrefl i)).trans (ite_eq_left rfl)]
      exact hT
    · rename_i hne
      have h1 := R.tables.2 t (by rw [hlen]; exact ht)
      rw [List.getElem_set_ne hne] at h1
      have er : rowsNow c.a r i n t = rowsNow c.a r i n' t := by unfold rowsNow; rw [ite_eq_right (c := t = i) (fun e ↦ hne e.symm), ite_eq_right (c := t = i) (fun e ↦ hne e.symm)]
      rw [er] at h1
      refine h1.keep (Same.of_range fun q hq ↦ ?_) fun b hb ↦ ?_
      · have et : (off P.tables (tableBytes * t)).toNat = P.tables.toNat + 224 * t := toNat_add_ofNat _ _ (by simp only [tableBytes]; omega)
        rw [inRange_iff (by rw [et]; simp only [tableBytes]; omega), et] at hq
        simp only [tableBytes] at hq
        have hqT : InRange P.tables (6 * tableBytes) q := (inRange_iff (by simp only [tableBytes]; omega)).mpr (by simp only [tableBytes]; omega)
        refine s.blocks _ tables_mem q hqT fun hx ↦ ?_
        rcases hx with hx | ⟨v, hv, hx⟩
        · rw [inRange_iff (by rw [hrec]; simp only [tableBytes]; omega), hrec] at hx
          simp only [tableBytes] at hx
          omega
        · have h0 : 0 < v.2 := by have := Nat.lt_of_le_of_lt (Nat.zero_le _) hx; omega
          have hms := state_mem hv h0
          have e := own_eq k0 tables_mem (bufs_mem (hbl.symm ▸ hi) hms) hqT hx
          refine (List.nodup_cons.mp (List.nodup_append.mp hnP).1).1 (e ▸ List.mem_flatMap.mpr ⟨_, ?_, hms⟩)
          rw [bufOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hbl.symm ▸ hi)]
          exact List.getElem_mem _
      · have hmt : b ∈ (bufOf P t).blocks := hb
        have hmb := bufs_mem (c := c) (pv := pv) (hbl.symm ▸ ht) hmt
        refine keep b hmb (fun e ↦ ?_) fun v hv e ↦ ?_
        · refine (List.nodup_cons.mp (List.nodup_append.mp hnP).1).1 (e ▸ List.mem_flatMap.mpr ⟨_, ?_, hmt⟩)
          rw [bufOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hbl.symm ▸ ht)]
          exact List.getElem_mem _
        · have h0 : 0 < v.2 := by have := h0v b hmb; rw [e] at this; simp only at this; omega
          exact bufs_apart hnT (hbl.symm ▸ ht) (hbl.symm ▸ hi) (fun e ↦ hne e.symm) hmt (e ▸ state_mem hv h0)
  · obtain ⟨h1, h2, h3⟩ := R.eqr
    exact ⟨sP.word c5 (by decide) h1, h2, es_keep h3 ((two _ (.head _)).head (by rw [Array.length_toList]; exact Nat.mul_le_mul_left _ h2))⟩
  · exact es_keep R.chi ((two _ (.tail _ (.head _))).head (Nat.mul_le_mul_left _ hch.le))

/-- **Table `i`'s form and the rest of its record** across a step that leaves them: what is left to prove is the message, the state and the weight. -/
theorem Held.table_of (he : Entry c) (h : Held c r i n T σ' lines P d rk sp bytes pv m) (s : Touch c L P pv i m m') (k0 : KeptC c (depth c.m0) σ' lines (P.blocks c.a.n ++ pv.block 1) m)
    (hr : ∀ o k, o + k ≤ tableBytes → (56 ≤ o ∧ o + k ≤ 152 ∨ 176 ≤ o ∧ o + k ≤ 200) → Same m.dmem m'.dmem (off (recOf P i) o) k) (hf : T'.form = T.form) (hcl : T'.cols = T.cols) (ht : T'.tau = T.tau)
    (hn : NextAt m'.dmem (recOf P i) T'.nextMessage) (hs : StateAt m'.dmem (off (recOf P i) 152) T.form.width n' (bufOf P i).state T'.state) (hw : ProverX64V3Clmul.Mle.EqEval.EAt m'.dmem (off (recOf P i) 200) T'.weight) :
    TableAt m'.dmem (recOf P i) (bufOf P i) (c.a.bufs.getD i default).slice n' T' := by
  obtain ⟨hT, hbl⟩ := h.table he
  have hi := h.lt
  have hnd := own_nodup k0
  have hnP : (P.blocks c.a.n).Nodup := (List.nodup_append.mp hnd).1
  have hnC := List.nodup_cons.mp (List.nodup_append.mp hnP).1
  have hib : i < P.bufs.length := hbl.symm ▸ hi
  have hw1 := (own_live k0 (tables_mem (c := c) (P := P) (pv := pv))).2.1
  unfold NoWrap at hw1
  simp only [tableBytes] at hw1
  have hrec : (recOf P i).toNat = P.tables.toNat + 224 * i := toNat_add_ofNat _ _ (by simp only [tableBytes]; omega)
  have hget : P.bufs[i] = bufOf P i := List.getElem_eq_getD _
  have hndi : (bufOf P i).blocks.Nodup := hget ▸ (List.nodup_flatMap.mp hnC.2).1 _ (List.getElem_mem hib)
  have hmT : ∀ b ∈ (bufOf P i).blocks, b ∈ P.bufs.flatMap TableBufs.blocks := fun b hb ↦ List.mem_flatMap.mpr ⟨_, List.getElem_mem hib, hget ▸ hb⟩
  -- A block of the form.
  have keep : ∀ b ∈ (bufOf P i).blocks, (∀ v, (bufOf P i).state = some v → b ≠ (v.1, 192 * v.2)) → Same m.dmem m'.dmem b.1 b.2 := fun b hb h2 ↦ Same.of_range fun q hq ↦ by
    have hm := bufs_mem (c := c) (pv := pv) hib hb
    refine s.blocks b hm q hq fun hx ↦ ?_
    rcases hx with hx | ⟨v, hv, hx⟩
    · rw [inRange_iff (by rw [hrec]; simp only [tableBytes]; omega), hrec] at hx
      simp only [tableBytes] at hx
      exact hnC.1 (own_eq k0 hm tables_mem hq ((inRange_iff (by simp only [tableBytes]; omega)).mpr (by simp only [tableBytes]; omega)) ▸ hmT b hb)
    · have h0 : 0 < v.2 := by have := Nat.lt_of_le_of_lt (Nat.zero_le _) hx; omega
      exact h2 v hv (own_eq k0 hm (bufs_mem hib (state_mem hv h0)) hq hx)
  have hform : FormAt m'.dmem (off (recOf P i) 56) (bufOf P i) T.form := by
    let b' : TableBufs := { bufOf P i with state := none }
    have hsub : ∀ x ∈ b'.blocks, x ∈ (bufOf P i).blocks ∧ ∀ v, (bufOf P i).state = some v → x ≠ (v.1, 192 * v.2) := fun x hx ↦ by
      have hx1 := List.mem_filter.mp hx
      have hx2 := hx1.1
      simp only [b', Option.toList_none, List.map_nil, List.append_nil] at hx2
      refine ⟨List.mem_filter.mpr ⟨List.mem_append_left _ hx2, hx1.2⟩, fun v hv e ↦ ?_⟩
      unfold TableBufs.blocks at hndi
      rw [List.filter_append] at hndi
      refine (List.nodup_append.mp hndi).2.2 x (List.mem_filter.mpr ⟨hx2, hx1.2⟩) x (List.mem_filter.mpr ⟨?_, hx1.2⟩) rfl
      rw [e, hv]
      exact .head _
    have h1 : FormAt m.dmem (off (recOf P i) 56) b' T.form := ⟨hT.form.lin, hT.form.groups, hT.form.rights, hT.form.used, hT.form.constant⟩
    have h2 := h1.keep (hr 56 96 (by decide) (.inl (by decide))) fun x hx ↦ keep x (hsub x hx).1 (hsub x hx).2
    exact ⟨h2.lin, h2.groups, h2.rights, h2.used, h2.constant⟩
  refine ⟨hn, hf ▸ hform, hf ▸ hs, ?_, ?_, hw⟩
  · rw [hcl]
    exact ⟨usize_keep hT.cols.1 (hr 176 8 (by decide) (.inr (by decide))), usize_keep hT.cols.2 (hr 184 8 (by decide) (.inr (by decide)))⟩
  · rw [ht]
    exact usize_keep hT.tau (hr 192 8 (by decide) (.inr (by decide)))

/-- **A table of the round**: its height, and a state if it is active. -/
theorem _root_.ProverAsm.Bus.X64.Table.Prove.Entry.active (he : Entry c) (hr : r < c.a.n) (h : transcriptRun (drawnAt c.a r) c.a.ps.sponge = some ((d, rk), sp, bytes)) (hi : i < 6) :
    (tabOf c.a r i d).tau < 56 ∧ (shrinkEqHigh d.eqr).size = 2 ^ varAt c.a r / 2 ∧ (varAt c.a r < (tabOf c.a r i d).tau → ∃ X, (tabOf c.a r i d).state = some X) := by
  obtain ⟨_, _, hdr⟩ := drawnAt_driver h
  obtain ⟨st, hR⟩ := he.rel hr.le hdr
  have hn := he.small
  have h6 := he.pre.2.2.2.2.2.1
  have hd6 := hR.length
  have hv : c.a.n - r = varAt c.a r + 1 := by unfold varAt; omega
  rw [hv] at hR
  have e : tabOf c.a r i d = if varAt c.a r < (d.tables.getD i default).tau then ((d.tables.getD i default).message d.eqr (varAt c.a r) (c.a.zeta.getD (varAt c.a r) 0) 0).2.1 else d.tables.getD i default := by
    unfold tabOf roundMsg
    rw [messages_eq]
    exact list_getD_map _ _ (by omega) _ _
  have hT := hR.table i hi
  have h56 : (d.tables.getD i default).tau < 56 := by
    rw [hT.tau]
    show (c.a.ts.map (·.tau)).getD i 0 < 56
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
    exact Nat.lt_of_le_of_lt (tau_le (List.getElem_mem _)) hn
  have ht : (tabOf c.a r i d).tau = (d.tables.getD i default).tau := by
    rw [e]
    split
    · unfold Table.message
      split <;> rfl
    · rfl
  refine ⟨ht ▸ h56, ?_, fun ha ↦ ?_⟩
  · have hz : (c.a.zeta.take (varAt c.a r)).length = varAt c.a r := by
      have h1 := hR.le
      have h2 : c.a.n ≤ c.a.zeta.length := he.pre.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [List.length_take]
      unfold varAt
      omega
    have h1 := hR.eqr (Nat.succ_pos _)
    rw [Nat.add_sub_cancel] at h1
    have h2 : (setupOf c.a.zeta c.a.ts).zeta = c.a.zeta := rfl
    rw [show (shrinkEqHigh d.eqr).size = d.eqr.size / 2 from Array.size_ofFn, h1, h2, size_eqTable, hz]
  · rw [ht] at ha
    rw [e, ite_eq_left ha]
    unfold Table.message
    split
    · rename_i p hp
      refine (hT.joined (Nat.lt_of_not_le fun hx ↦ ?_) (Nat.succ_pos _)).imp fun X hX ↦ hX.1
      rw [(hT.waiting hx).1] at hp
      cases hp
    · exact ⟨_, rfl⟩

end

end

#guard_axioms Held.touch
#guard_axioms Held.table_of
#guard_axioms Entry.active
#guard_axioms Held.next
#guard_axioms Held.last
#guard_axioms BindCut.held

end ProverAsm.Bus.X64.Table.Prove.Bind
