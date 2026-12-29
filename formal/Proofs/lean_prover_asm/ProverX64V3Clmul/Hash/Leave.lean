module

public import ProverX64V3Clmul.Hash.Scan
public import ProverX64V3Clmul.Runtime.Ghost.CfgOk

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: a leaf at another cut

`Leave`: a step's leaf at another cut; `Leave.go` the step's end, `to54`, `to61` those at the resize's
scan's cuts. `walkC`: a walk from a cut under the call's run, its regions the run's (`cut_in`). `TT_big`, `TT_ge`: the measure's scale.
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable ProverAsm.Statement.TranscriptTier

@[expose] public section

variable [Host]

/-- At cut `j`. -/
abbrev AtC (k : Nat) {C : Copy} (c : Ctx C) (j : Nat) (g : Nat → BitVec 64) (st : MachineState) : Prop :=
  At2 k c.m0 frameSize (Out c) (heap c j) (node C j) (factW c j) g st c.rel

/-- The ghosts after an edge from cut `j` under `σ`. -/
abbrev gN (k : Nat) (C : Copy) (j : Nat) (σ : List (Nat × Sym)) (g : Nat → BitVec 64) (d : MachineData) :
    Nat → BitVec 64 := gOf σ ((node C j).envAt k g d)

/-- From `st'`, what `Goal` asks from cut `j` at `st`. -/
abbrev End (k : Nat) {C : Copy} (c : Ctx C) (j : Nat) (g : Nat → BitVec 64) (st st' : MachineState) : Prop :=
  Eventually c.E.tr (fun st' ↦ Q c st' ∨ ∃ j' g', AtC k c j' g' st' ∧
    μ c j' g' st'.data < μ c j g st.data) st'

/-- **A leaf from cut `j` at cut `j'`** under `σ`: its state `S`, its writes in the ranges `lim`, those
in `j`'s windows `ws` in `j'`'s heap. -/
structure Leave (k : Nat) {C : Copy} (c : Ctx C) (j : Nat) (g : Nat → BitVec 64) (st : MachineState)
    (S : SState) (st' : MachineState) (σ : List (Nat × Sym)) (lim : List (Nat × Nat × Nat))
    (ws : List (Nat × Nat)) (j' : Nat) : Prop where
  cA : CutOk C (node C j) ws
  hA : AtC k c j g st
  hm : Match ((node C j).envAt k g st.data) S st'.data
  pc : st'.pc = Host.addrOf (k + (node C j').i)
  ok : eOk σ (node C j) (node C j') S lim = true
  hw : ∀ a, InRegions ((wOf lim ws).map fun q => (g q.1, q.2)) a → heap c j' (gN k C j σ g st.data) a
  hH : ∀ a, heap c j g a → heap c j' (gN k C j σ g st.data) a

end

public section

variable [Host] {k : Nat} {C : Copy} {c : Ctx C} {code : List Directive} {jt : List (Nat × Nat)}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-! ## The cuts' windows -/

theorem cut33 : CutOk C (node C 1) [] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut42 : CutOk C (node C 2) [(21, 16)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut54 : CutOk C (node C 3) [(31, 16)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut61 : CutOk C (node C 4) [(31, C.ksz)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut73 : CutOk C (node C 5) [(31, 16)] := ⟨rfl, rfl, rfl, rfl⟩
theorem cut131 : CutOk C (node C 10) [] := ⟨rfl, rfl, rfl, rfl⟩

end

public section

section
variable [Kraken.Labels] {C : Copy} {c : Ctx C}

/-- The frame's bytes are on the callee's side of the call's stack. -/
theorem frame_scr (he : Entry c) {a : BitVec 64} (h : InRange c.base 112 a) : scratch c.m0 c.n a := by
  obtain ⟨hr1, hr2, hr3, hr4⟩ := he.rsp
  have hn : c.n = c.S + 112 := rfl
  have hF : frameSize = 112 := rfl
  have hL : rspOf c.m0 - BitVec.ofNat 64 c.n = c.low := rfl
  unfold scratch
  rw [inRange_iff (by omega)] at h
  rw [hL, inRange_iff (by omega)]
  omega

theorem low_scr (he : Entry c) {a : BitVec 64} (h : InRange c.low c.S a) : scratch c.m0 c.n a := by
  obtain ⟨hr1, hr2, hr3, hr4⟩ := he.rsp
  have hn : c.n = c.S + 112 := rfl
  have hF : frameSize = 112 := rfl
  have hL : rspOf c.m0 - BitVec.ofNat 64 c.n = c.low := rfl
  unfold scratch
  rw [inRange_iff (by omega)] at h
  rw [hL, inRange_iff (by omega)]
  omega

end

variable [Host] {k : Nat} {C : Copy} {c : Ctx C} {code : List Directive} {jt : List (Nat × Nat)}
  {g : Nat → BitVec 64} {st st' : MachineState}

/-- Ranges of the frame and of the header. -/
@[expose] def BaseLim (lim : List (Nat × Nat × Nat)) : Prop :=
  ∀ q ∈ lim, (q.1 = 0 ∧ q.2.2 ≤ 112) ∨ (q.1 = 1 ∧ q.2.2 ≤ 32)

section
variable {A : Cut2} {lim : List (Nat × Nat × Nat)}

/-- A cut over the base regions: its frame and header. -/
theorem base_reg (_ : C.Ok) (hrs : ∃ ws, A.rs = base5 ++ ws) (h17 : g 17 = c.base) (h5 : g 5 = c.hdr) (d : MachineData) :
    (A.envAt k g d).regions[0]? = some (c.base, 120) ∧ (A.envAt k g d).regions[1]? = some (c.hdr, 32) := by
  obtain ⟨ws, hrs⟩ := hrs
  constructor
  · show (A.regions g)[0]? = _
    rw [Cut.regions_get, hrs, ← h17]; rfl
  · show (A.regions g)[1]? = _
    rw [Cut.regions_get, hrs, ← h5]; rfl

/-- Ranges of the frame and the header, as bytes. -/
theorem inLim_base (he : Entry c) (hrs : ∃ ws, A.rs = base5 ++ ws) (h17 : g 17 = c.base) (h5 : g 5 = c.hdr)
    {d : MachineData} (hl : BaseLim lim) {a : BitVec 64} (h : InLim (A.envAt k g d) lim a) :
    InRange c.base 112 a ∨ InRange c.hdr 32 a := by
  obtain ⟨h0, h1⟩ := base_reg (k := k) he.ok hrs h17 h5 d
  obtain ⟨q, hq, b, sz, hb, ha, ha'⟩ := h
  have hf := he.frame_clean.1
  have hh := he.hdr_noWrap
  unfold NoWrap at hf
  rcases hl q hq with ⟨hq0, hq2⟩ | ⟨hq0, hq2⟩
  · rw [hq0, h0] at hb
    cases hb
    exact .inl ((inRange_iff (by omega)).2 (by omega))
  · rw [hq0, h1] at hb
    cases hb
    exact .inr ((inRange_iff (by omega)).2 (by omega))

end

/-- Each cut is one over `base5`, its label regions and the pool read-only. -/
theorem node_ok (C : Copy) : ∀ j, (∃ ws, (node C j).rs = base5 ++ ws ∧ (node C j).labels = C.labsI) ∧ 2 ∈ (node C j).ro ∧ 3 ∈ (node C j).ro ∧
    4 ∈ (node C j).ro
  | 0 => ⟨⟨[], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 1 => ⟨⟨[], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 2 => ⟨⟨[(21, 16)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 3 => ⟨⟨[(31, 16)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 4 => ⟨⟨[(31, C.ksz)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 5 => ⟨⟨[(31, 16)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 6 => ⟨⟨[(31, 16)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 7 => ⟨⟨[(31, 1), (24, 16)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 8 => ⟨⟨[(31, 1)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 9 => ⟨⟨[(31, 1), (32, C.esz), (33, C.esz)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 10 => ⟨⟨[], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 11 => ⟨⟨[], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 12 => ⟨⟨[(31, 32)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 13 => ⟨⟨[(31, 16)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 14 => ⟨⟨[], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 15 => ⟨⟨[], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 16 => ⟨⟨[(31, 1)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 17 => ⟨⟨[(31, C.ksz)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 18 => ⟨⟨[(31, 16)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 19 => ⟨⟨[(31, 16)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 20 => ⟨⟨[(31, 1), (21, 16)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 21 => ⟨⟨[(31, 1)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 22 => ⟨⟨[(31, 1)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 23 => ⟨⟨[(31, 1)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 24 => ⟨⟨[(31, 1), (48, C.esz), (58, C.esz), (60, 1)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | 25 => ⟨⟨[(31, 1), (48, C.esz), (58, C.esz)], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩
  | _ + 26 => ⟨⟨[], rfl, rfl⟩, List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- Each cut's writes so far are in the frame and the header. -/
theorem node_dirty (C : Copy) : ∀ j, BaseLim (node C j).dirty := by
  intro j
  match j with
  | 0 => intro q hq; simp only [node, Copy.entry, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 1 => intro q hq; simp only [node, Copy.c33, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 2 => intro q hq; simp only [node, Copy.c42, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 3 => intro q hq; simp only [node, Copy.c54, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 4 => intro q hq; simp only [node, Copy.c61, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 5 => intro q hq; simp only [node, Copy.c73, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 6 => intro q hq; simp only [node, Copy.c103, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 7 => intro q hq; simp only [node, Copy.c77, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 8 => intro q hq; simp only [node, Copy.c83, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 9 => intro q hq; simp only [node, Copy.c90, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 10 => intro q hq; simp only [node, Copy.c131, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 11 => intro q hq; simp only [node, Copy.c150, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> simp
  | 12 => intro q hq; simp only [node, Copy.c161, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 13 => intro q hq; simp only [node, Copy.c173, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 14 => intro q hq; simp only [node, Copy.c178, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 15 => intro q hq; simp only [node, Copy.c188, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 16 => intro q hq; simp only [node, Copy.c264, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 17 => intro q hq; simp only [node, Copy.c193, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 18 => intro q hq; simp only [node, Copy.c199, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 19 => intro q hq; simp only [node, Copy.c239, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 20 => intro q hq; simp only [node, Copy.c204, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 21 => intro q hq; simp only [node, Copy.c210, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 22 => intro q hq; simp only [node, Copy.c254, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 23 => intro q hq; simp only [node, Copy.c259, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 24 => intro q hq; simp only [node, Copy.c228, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | 25 => intro q hq; simp only [node, Copy.c280, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp
  | _ + 26 => intro q hq; simp only [node, Copy.c284, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl; simp

/-- What the call may write, by the parts of a cut's frame. -/
theorem foot_in (he : Entry c) {a : BitVec 64} (h : (InRange c.base 112 a ∨ InRange c.hdr 32 a) ∨ (Heapish c a ∨ InRegions c.blk a) ∨ Out c a ∨ Unm c.m0 a) :
    c.Foot a := by
  rcases h with (h | h) | ((h | h) | h) | (h | h | h) | h
  · exact .inr (.inl (frame_scr he h))
  · exact .inr (.inr (.inl (.inl h)))
  · exact .inl h
  · exact .inr (.inr (.inr h))
  · exact .inr (.inr (.inl (.inr h)))
  · exact .inl h
  · exact .inr (.inl (low_scr he h))
  · exact .inr (.inr (.inl (.inr h)))
  · exact .inr (.inr (.inr h))

/-- **At a cut the memory is the entry's outside what the call may write.** -/
theorem same_at (he : Entry c) {j : Nat} (hA : AtC k c j g st) : SameOutside c.m0.dmem st.data.dmem c.Foot := by
  obtain ⟨⟨ws, hrs, hlb⟩, -⟩ := node_ok C j
  obtain ⟨h17, h5, -⟩ := base_ghosts' he.ok hrs hlb hA
  refine hA.frame.mono fun a ha => foot_in he ?_
  rcases ha with h | h | h | h
  · exact .inl (inLim_base he ⟨ws, hrs⟩ h17 h5 (node_dirty C j) h)
  · exact .inr (.inl (fact_heap hA.p.1 h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

/-- **So it is after a leaf that writes the frame and the header.** -/
theorem same_leaf (he : Entry c) {j : Nat} (hA : AtC k c j g st) {S : SState} (hm : Match ((node C j).envAt k g st.data) S st'.data)
    {lim : List (Nat × Nat × Nat)} (hw : writesWithin S lim = true) (hl : BaseLim lim) :
    SameOutside c.m0.dmem st'.data.dmem c.Foot := by
  obtain ⟨⟨ws, hrs, hlb⟩, -⟩ := node_ok C j
  obtain ⟨h17, h5, -⟩ := base_ghosts' he.ok hrs hlb hA
  exact ((same_at he hA).trans (hm.sameOutside_within hA.wf hw)).mono fun a ha =>
    ha.elim id fun h => foot_in he (.inl (inLim_base he ⟨ws, hrs⟩ h17 h5 hl h))

/-- **A cut's regions are the run's**: the frame, the header, the GOT slots and the pool, the windows in live blocks. -/
theorem cut_in (hE : c.E.Ok) (he : Entry c) {j : Nat} (hA : AtC k c j g st) :
    (node C j).In (c.E.Rd st.data.dmem) (c.E.Wr st.data.dmem) g := by
  obtain ⟨⟨ws, hrs, hlb⟩, hr2, hr3, hr4⟩ := node_ok C j
  obtain ⟨h17, h5, hl⟩ := base_ghosts' he.ok hrs hlb hA
  have hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), ((node C j).regions g)[r]? = some (b, n) → ∀ i < n,
      c.E.Rd st.data.dmem (b + BitVec.ofNat 64 i) ∧ (r ∉ (node C j).ro → c.E.Wr st.data.dmem (b + BitVec.ofNat 64 i)) := by
    intro r b n hb i hi
    rcases Nat.lt_or_ge r 5 with hlt | hge
    · rw [base_regions hrs h17 h5 hl hlt] at hb
      match r, hb with
      | 0, hb => cases hb; exact (hE.stk _ _ (he.stk _ (he.frame_scratch hi))).imp_right fun h _ => h
      | 1, hb => cases hb; exact (he.hdrE _ _ (inRange_add _ hi)).imp_right fun h _ => h
      | 2, hb => cases hb; exact ⟨hE.got _ _ (by decide) (by decide) _ (inRange_add _ hi), fun h => absurd hr2 h⟩
      | 3, hb => cases hb; exact ⟨hE.got _ _ (by decide) (by decide) _ (inRange_add _ hi), fun h => absurd hr3 h⟩
      | 4, hb => cases hb; exact ⟨he.poolE _ _ ⟨_, he.pool_mem, inRange_add _ hi⟩, fun h => absurd hr4 h⟩
    · obtain ⟨⟨σ', h1, h2, h3⟩, h4⟩ := hA.p.2 r b n hge hb
      exact (hE.live σ' _ h1 h2 _ (h3 i hi)).imp_right fun h _ => h (he.thaw _ (same_at he hA) _
        (foot_in he (.inr (.inr ((h4 i hi).imp_right fun h => by unfold Unm; rw [h]; rfl)))))
  exact hreg

/-- **A walk from a cut** under the run. -/
theorem walkC (hE : c.E.Ok) (hp : Placed code k) (he : Entry c) {j : Nat} (hA : AtC k c j g st) {cuts : List Nat} {lv : List Leaf}
    (hw : run code jt cuts (node C j).i (node C j).S = some lv)
    (hret : AllOf (fun lf ↦ lf.stop.RetOk ((node C j).envAt k g st.data) k) lv) {R : MachineState → Prop}
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds ((node C j).envAt k g st.data) k st' → Eventually c.E.tr R st') lv) :
    Eventually c.E.tr R st := At2.walkE hE hp hA (cut_in hE he hA) hw hret cont

/-- The caller's blocks are live at a cut. -/
theorem alive_at {j : Nat} (hA : AtC k c j g st) (h : j ≠ 0 ∧ j ≠ 11 := by decide) : Alive c st.data := fact_alive h hA.p.1

/-- No windows. -/
theorem accW_nil {j : Nat} (hrs : (node C j).rs = base5 ++ []) {g : Nat → BitVec 64} {d : MachineData} : AccW c j g d := accW_of hrs trivial

/-! ## A leaf at another cut -/

section
variable {j j' : Nat} {S : SState} {σ : List (Nat × Sym)} {lim : List (Nat × Nat × Nat)}
  {ws : List (Nat × Nat)}

theorem Leave.wr (L : Leave k c j g st S st' σ lim ws j') (ok : C.Ok) :
    Wr c (InRegions ((wOf lim ws).map fun q => (g q.1, q.2))) st.data st'.data :=
  leaf_wr ok L.cA L.hA L.hm L.ok

/-- A leaf writing the frame alone. -/
theorem Leave.fr (L : Leave k c j g st S st' σ lim ws j') (ok : C.Ok) (hl : wOf lim ws = []) :
    Wr c (fun _ => False) st.data st'.data :=
  leaf_fr ok L.cA L.hA L.hm L.ok hl

/-- **A step's end at another cut.** -/
theorem Leave.go (L : Leave k c j g st S st' σ lim ws j') (ok : C.Ok) {wsB : List (Nat × Nat)}
    (cB : CutOk C (node C j') wsB)
    (hwinB : AllOf (fun q => Win c st'.data (gN k C j σ g st.data q.1) q.2) wsB)
    (happ : PaW (gN k C j σ g st.data) (node C j').ro 5 wsB)
    (hal : AllOf (fun q => q.1.eval ((node C j').envAt k (gN k C j σ g st.data) st'.data) =
      ((node C j').envAt k (gN k C j σ g st.data) st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2)
      (node C j').aliases)
    (hbd : AllOf (fun q => (q.1.eval ((node C j').envAt k (gN k C j σ g st.data) st'.data)).toNat < q.2)
      (node C j').bounds)
    (hP : fact c j' (gN k C j σ g st.data) st'.data)
    (hμ : μ c j' (gN k C j σ g st.data) st'.data < μ c j g st.data) : End k c j g st st' :=
  Hash.go ok L.cA cB L.hA L.hm L.pc L.ok L.hw L.hH hwinB happ hal hbd hP hμ

/-- No window written. -/
theorem no_win {l : List (Nat × Nat)} {a : BitVec 64} {X : Prop} (hl : l = [])
    (h : InRegions (l.map fun q => (g q.1, q.2)) a) : X := by
  subst hl
  obtain ⟨_, h, -⟩ := h
  cases h

/-- **A step's end at the scan's next group** (links' 54). -/
theorem to54 (he : Entry c) (L : Leave k c j g st S st' σ lim ws 3)
    (h31 : gN k C j σ g st.data 31 = BinOp.apply .add .W64 (gN k C j σ g st.data 30) (BitVec.ofNat 64 16))
    (hP : P54 c (gN k C j σ g st.data) st'.data)
    (hμ : μ c 3 (gN k C j σ g st.data) st'.data < μ c j g st.data) : End k c j g st st' := by
  have h0 := mask_ne_of_items he (hP.scan.items hP.left)
  have hle := left_le he.rep hP.scan.left hP.left
  have hW := win_oldBlk he hP.cp.newt.alive h0
  have hN := old_blkN he h0
  have h31' : gN k C j σ g st.data 31 = c.ctrl + BitVec.ofNat 64 ((gN k C j σ g st.data 27).toNat + 16) := by
    rw [h31, add64, hP.scan.r10, ← addr_add, ofNat_self]
  refine L.go he.ok cut54 ⟨?_, trivial⟩ ⟨trivial, trivial⟩ ⟨?_, trivial⟩ ⟨align16 ?_, trivial⟩ hP hμ
  · show Win c st'.data (gN k C j σ g st.data 31) 16
    rw [h31']
    exact win_ctrl hW hN (by decide) (by omega)
  · show gN k C j σ g st.data 30 = gN k C j σ g st.data 31 + BitVec.ofInt 64 (-16)
    rw [h31, add64]
    exact alias16 _
  · show (gN k C j σ g st.data 31).toNat % 16 = 0
    rw [h31', hN.ctrlN (by omega)]
    have h1 := he.tab.align
    have h2 := hP.scan.al
    omega

/-- **A step's end at a full bucket left** (links' 61). -/
theorem to61 (he : Entry c) (L : Leave k c j g st S st' σ lim ws 4) {x y : Sym}
    (h31 : gN k C j σ g st.data 31 = (C.keyB x y).eval ((node C j).envAt k g st.data))
    (h27 : gN k C j σ g st.data 27 = x.eval ((node C j).envAt k g st.data))
    (h28 : gN k C j σ g st.data 28 = y.eval ((node C j).envAt k g st.data))
    (h21 : gN k C j σ g st.data 21 = g 21) (hP : P61 c (gN k C j σ g st.data) st'.data)
    (hμ : μ c 4 (gN k C j σ g st.data) st'.data < μ c j g st.data) : End k c j g st st' := by
  obtain ⟨-, hle, -, -, h0, -⟩ := hP.scan.bucket he
  have hW := win_oldBlk he hP.cp.newt.alive h0
  have hN := old_blkN he h0
  have hsz := hN.sz
  have h31' : gN k C j σ g st.data 31 =
      HashTable.bucketAt c.ctrl C.esz ((gN k C j σ g st.data 27).toNat + low1 (gN k C j σ g st.data 28)) := by
    rw [h31, keyB_eval he.ok (by rw [← h27, ← h28]; omega), ← h27, ← h28]
    show HashTable.bucketAt (g 21) _ _ = _
    rw [← h21, hP.cp.base.ctrl]
  refine L.go he.ok cut61 ⟨?_, trivial⟩ ⟨trivial, trivial⟩ ⟨?_, trivial⟩ trivial hP hμ
  · show Win c st'.data (gN k C j σ g st.data 31) C.ksz
    rw [h31']
    exact win_bk hW hN hle (he.ok.k2.trans he.ok.e1)
  · refine (keyA_eval he.ok (env := (node C 4).envAt k (gN k C j σ g st.data) st'.data) (x := v 27)
      (y := v 28) (by show (gN k C j σ g st.data 27).toNat + low1 (gN k C j σ g st.data 28) < _; omega)).trans ?_
    show HashTable.bucketAt (gN k C j σ g st.data 21) C.esz _ + _ =
      gN k C j σ g st.data 31 + BitVec.ofInt 64 (C.esz : Int)
    rw [h31', BitVec.ofInt_natCast, hP.cp.base.ctrl]
    rfl

end

/-! ## The measure -/

theorem TT_big : 2 ^ 210 ≤ TT := scale.2

theorem TT_pos : 0 < TT := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) TT_big

/-- Below `2^64` entries' measures are below the scale. -/
theorem scale_ge {n T : Nat} (h : 2 ^ 210 ≤ T) (hn : n < 2 ^ 64) : n * 2 ^ 70 + 2 ^ 69 ≤ T := by
  have : 2 ^ 135 ≤ 2 ^ 210 := Nat.pow_le_pow_right (by decide) (by decide)
  omega

/-- The resize's measures are below a phase's. -/
theorem TT_ge (x : BitVec 64) : x.toNat * 2 ^ 70 + 2 ^ 69 ≤ TT := scale_ge TT_big x.isLt

end

end ProverX64V3Clmul.Hash
