module

public import ProverAsm.Commit.X64.Rows.CosetCuts
public import ProverAsm.Commit.X64.Rows.DedupRun
public import ProverAsm.Commit.X64.Rows.RebuildJob
public import ProverAsm.Commit.X64.Rows.NextCall
import ProverAsm.Heavy

/-!
# `rows` of a codeword that keeps nothing: the facts of the cosets' loop

`RebC` is what stays from the end of `dedup` to the dispatch: the plan, and the numbers of the sub-blocks in their block,
one of the call's live blocks `L`. `RebI` adds the records of the cosets `cs` of the first `i` sub-blocks: `RecsAt` their
words, `RowsIn` their rows.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.RebuildNext (IsRun)
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term

set_option Elab.async false

@[expose] public section

/-- The six words of a coset's record. -/
def recordW (gg : Nat) (subs : List Nat) (c : Coset) : List Nat :=
  [c.lo, c.lo + c.r, subs.getD c.lo 0 / 2 ^ gg, c.r, c.q.toNat, c.r]

/-- The record of `c` is at `a`. -/
def RecordAt (d : DataMem) (a : BitVec 64) (gg : Nat) (subs : List Nat) (c : Coset) : Prop :=
  ∀ u < 6, UsizeAt d (off a (8 * u)) ((recordW gg subs c).getD u 0)

/-- The records of `cs` are at `a`. -/
def RecsAt (d : DataMem) (a : BitVec 64) (gg : Nat) (subs : List Nat) (cs : List Coset) : Prop :=
  ∀ j (h : j < cs.length), RecordAt d (off a (48 * j)) gg subs cs[j]

/-- The rows of each coset of `cs` are in its block. -/
def RowsIn (d : DataMem) (gg : Nat) (subs : List Nat) (cs : List Coset) : Prop :=
  ∀ c ∈ cs, ∀ t < c.r, UsizeAt d (off c.q (8 * t)) (subs.getD (c.lo + t) 0 % 2 ^ gg)

/-- The block of a coset's rows. -/
def Coset.blk (c : Coset) : BitVec 64 × Nat := (c.q, 8 * c.r)

/-- The ghosts of `RebC`. -/
def fixR (N start deep maxG nl n cnt w : Nat) : List (Nat × BitVec 64) :=
  fixN N start deep maxG nl n cnt ++ [(28, BitVec.ofNat 64 w), (57, BitVec.ofNat 64 (N - start)),
    (58, BitVec.ofNat 64 (2 ^ (deep - start)))]

/-- The ghosts of `fixR`, with the block's. -/
def keepR : List Nat := [24, 21, 22, 23, 25, 36, 38, 39, 40, 28, 57, 58]

/-- The ghosts that `next` leaves of the loop's. -/
def keepI : List Nat := 41 :: 42 :: 52 :: 53 :: keepR

section
variable [Host]

/-- **From the end of `dedup` to the dispatch.** -/
structure RebC (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat)
    (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  df : d.df = false
  fix : ∀ p ∈ fixR N start deep maxG nl n ps.length (subsOf ps (N - deep)).length, g p.1 = p.2
  blks : Blks rt σ0 m0 L d
  mem : (g 24, 8 * ps.length) ∈ L
  subs : ∀ i (h : i < (subsOf ps (N - deep)).length), UsizeAt d.dmem (off (g 24) (8 * i)) (subsOf ps (N - deep))[i]

/-- **In the loop over the cosets**: `cs` are those of the first `i` sub-blocks; their records are at `g 41`, in a block of
`cap`. -/
structure RebI (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (N start deep maxG nl n : Nat) (ps : List Nat)
    (L : List (BitVec 64 × Nat)) (cap : Nat) (cs : List Coset) (i : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends RebC rt σ0 m0 N start deep maxG nl n ps L g d where
  perm : L.Perm ((g 41, 48 * cap) :: (g 24, 8 * ps.length) :: cs.map Coset.blk)
  cos : Cosets (deep - start) (subsOf ps (N - deep)) i cs
  recs : RecsAt d.dmem (g 41) (deep - start) (subsOf ps (N - deep)) cs
  rows : RowsIn d.dmem (deep - start) (subsOf ps (N - deep)) cs
  cap0 : 0 < cap
  len : cs.length ≤ cap
  g42 : g 42 = BitVec.ofNat 64 cap
  g52 : g 52 = BitVec.ofNat 64 cs.length
  g53 : g 53 = BitVec.ofNat 64 (48 * cs.length + 40)

end

end

public section

theorem length_subsOf (ps : List Nat) (ls : Nat) : (subsOf ps ls).length ≤ ps.length := by
  have := (dedupConsec_sublist (ps.map (· / 2 ^ ls))).length_le
  rwa [List.length_map] at this

/-- Sorted positions below `2 ^ N` are in at most `2 ^ deep` sub-blocks. -/
theorem subsOf_le {ps : List Nat} {N deep : Nat} (hdN : deep ≤ N) (hsort : ps.Pairwise (· ≤ ·))
    (hlt : ∀ q ∈ ps, q < 2 ^ N) : (subsOf ps (N - deep)).length ≤ 2 ^ deep := by
  have key : ∀ l : List Nat, l.Pairwise (· ≤ ·) → (ProverAsm.Model.Ntt.dedupConsec l).Pairwise (· < ·) := fun l => by
    induction l with
    | nil => exact fun _ => List.Pairwise.nil
    | cons a l ih =>
      intro h
      rw [List.pairwise_cons] at h
      have ih := ih h.2
      have hs := dedupConsec_sublist l
      simp only [ProverAsm.Model.Ntt.dedupConsec]
      split
      · rename_i b bs hb
        rw [hb] at ih hs
        split
        · exact ih
        · rename_i hne
          refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih⟩
          have hab := h.1 b (hs.subset List.mem_cons_self)
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · have := (List.pairwise_cons.mp ih).1 x hx
            omega
      · exact List.pairwise_singleton _ _
  have hp : (subsOf ps (N - deep)).Pairwise (· < ·) := key _ (List.pairwise_map.mpr (hsort.imp fun h => Nat.div_le_div_right (c := 2 ^ (N - deep)) h))
  have hb : ∀ q ∈ subsOf ps (N - deep), q < 2 ^ deep := fun q hq => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ((dedupConsec_sublist _).subset hq)
    refine Nat.div_lt_of_lt_mul ?_
    rw [← Nat.pow_add, show N - deep + deep = N by omega]
    exact hlt p hp
  have hi : ∀ i (h : i < (subsOf ps (N - deep)).length), i ≤ (subsOf ps (N - deep))[i] := fun i => by
    induction i with
    | zero => exact fun _ => Nat.zero_le _
    | succ i ih =>
      intro h
      have h1 := ih (by omega)
      have h2 := List.pairwise_iff_getElem.mp hp i (i + 1) (by omega) h (Nat.lt_succ_self i)
      omega
  rcases Nat.eq_zero_or_pos (subsOf ps (N - deep)).length with h0 | h0
  · exact h0 ▸ Nat.zero_le _
  · have h1 := hi ((subsOf ps (N - deep)).length - 1) (by omega)
    have h2 := hb _ (List.getElem_mem (l := subsOf ps (N - deep)) (by omega : (subsOf ps (N - deep)).length - 1 < _))
    omega

/-! ## The records and the rows where their bytes are the same -/

theorem RecsAt.move {d d' : DataMem} {a a' : BitVec 64} {gg : Nat} {subs : List Nat} {cs : List Coset}
    (h : RecsAt d a gg subs cs) (hs : ∀ i < 48 * cs.length,
      d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) : RecsAt d' a' gg subs cs :=
  fun j hj u hu => by
    refine UsizeAt.move (h j hj u hu) fun i hi => ?_
    simp only [off, addr_add]
    exact hs _ (by omega)

/-- One more record. -/
theorem RecsAt.snoc {d : DataMem} {a : BitVec 64} {gg : Nat} {subs : List Nat} {cs : List Coset} {c : Coset}
    (h : RecsAt d a gg subs cs) (hc : RecordAt d (off a (48 * cs.length)) gg subs c) :
    RecsAt d a gg subs (cs ++ [c]) := fun j hj => by
  rcases Nat.lt_or_ge j cs.length with h1 | h1
  · rw [List.getElem_append_left h1]
    exact h j h1
  · rw [List.length_append, List.length_singleton] at hj
    obtain rfl : j = cs.length := by omega
    rw [List.getElem_append_right (Nat.le_refl _)]
    simpa using hc

theorem RowsIn.same {d d' : DataMem} {gg : Nat} {subs : List Nat} {cs : List Coset} {L : List (BitVec 64 × Nat)}
    (h : RowsIn d gg subs cs) (hs : SameBlks L d d') (hm : ∀ c ∈ cs, c.blk ∈ L) : RowsIn d' gg subs cs :=
  fun c hc t ht => UsizeAt.of_eq (h c hc t ht) fun u hu => by
    rw [off, addr_add]
    exact hs c.blk (hm c hc) _ (by show 8 * t + u < 8 * c.r; omega)

section
variable [Host] {k : Nat} {rt : Runtime} {S N start deep maxG nl n : Nat} {σ0 : RtState} {ps : List Nat}
  {m0 : MachineData} {c : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g g' : Nat → BitVec 64} {st st1 : MachineState}
  {L L' : List (BitVec 64 × Nat)} {cap i : Nat} {cs : List Coset} {Sy : SState} {d d' : MachineData}

/-- `RebC` where the bytes of its block are the same. -/
theorem RebC.move (h : RebC rt σ0 m0 N start deep maxG nl n ps L g d) {L2 : List (BitVec 64 × Nat)}
    (hs : SameBlks L2 d.dmem d'.dmem) (hm2 : (g 24, 8 * ps.length) ∈ L2) (hb : Blks rt σ0 m0 L' d')
    (hm : (g 24, 8 * ps.length) ∈ L') (hdf : d'.df = false) (hg : ∀ j ∈ keepR, g' j = g j) :
    RebC rt σ0 m0 N start deep maxG nl n ps L' g' d' := by
  have h24 : g' 24 = g 24 := hg 24 (by decide)
  have hle := length_subsOf ps (N - deep)
  refine ⟨hdf, fun p hp => ?_, hb, by rw [h24]; exact hm, fun i hi => ?_⟩
  · refine (hg p.1 ?_).trans (h.fix p hp)
    simp only [fixR, fixN, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | rfl | rfl | rfl <;> simp [keepR]
  · rw [h24]
    refine UsizeAt.of_eq (h.subs i hi) fun u hu => ?_
    rw [off, addr_add]
    exact hs _ hm2 _ (by dsimp only; omega)

/-- `RebI` where the bytes of its blocks are the same. -/
theorem RebI.move (h : RebI rt σ0 m0 N start deep maxG nl n ps L cap cs i g d) (hs : SameBlks L d.dmem d'.dmem)
    (hb : Blks rt σ0 m0 L d') (hdf : d'.df = false) (hg : ∀ j ∈ keepI, g' j = g j) :
    RebI rt σ0 m0 N start deep maxG nl n ps L cap cs i g' d' := by
  have h41 : g' 41 = g 41 := hg 41 (by decide)
  have h24 : g' 24 = g 24 := hg 24 (by decide)
  exact
    { toRebC := h.toRebC.move hs h.mem hb h.mem hdf fun j hj =>
        hg j (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj))))
      perm := by rw [h41, h24]; exact h.perm
      cos := h.cos
      recs := by
        rw [h41]
        refine h.recs.move fun i hi => hs (g 41, 48 * cap) (h.perm.mem_iff.mpr List.mem_cons_self) _ ?_
        have := h.len
        dsimp only
        omega
      rows := h.rows.same hs fun c hc => h.perm.mem_iff.mpr
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hc)))
      cap0 := h.cap0
      len := h.len
      g42 := (hg 42 (by decide)).trans h.g42
      g52 := (hg 52 (by decide)).trans h.g52
      g53 := (hg 53 (by decide)).trans h.g53 }

/-- **The bytes of a block after a leaf** that writes the frame, and the bytes `lo` to `hi` of region 7. -/
theorem blk_keep (hC : Ctx 608 S [] σ0 m0)
    (hA : At2 k m0 608 (Out 608 [] σ0 S m0) (Hp σ0 m0) c P g st (rtRel σ0.own)) (hc : Std1 c = true)
    (hb : Blks rt σ0 m0 L st.data) (hm : Match (c.envAt k g st.data) Sy st1.data) {lo hi z : Nat} {x : BitVec 64}
    (hr7 : (c.regions g)[7]? = some (x, z)) (hnw : NoWrap x z) (hhi : hi ≤ z)
    (hw : writesWithin Sy [(0, 0, 608), (7, lo, hi)] = true) {b : BitVec 64 × Nat} (hbL : b ∈ L) {j : Nat} (hj : j < b.2)
    (hout : ∀ t, lo ≤ t → t < hi → b.1 + BitVec.ofNat 64 j ≠ x + BitVec.ofNat 64 t) :
    st1.data.dmem.get? (b.1 + BitVec.ofNat 64 j) = st.data.dmem.get? (b.1 + BitVec.ofNat 64 j) := by
  obtain ⟨hS0, hS1⟩ := hC.stack
  have := hC.hS
  refine hm.sameOutside_within hA.wf hw _ fun ⟨q, hq, b', z', hb', h1, h2⟩ => ?_
  rcases List.mem_cons.mp hq with rfl | hq
  · have hb' : (c.regions g)[0]? = some (b', z') := hb'
    rw [region1_eq hA hc (by decide)] at hb'
    cases hb'
    dsimp only at h1 h2
    have h608 := rsp_sub (x := rspOf m0) (n := 608) (by omega)
    obtain ⟨t, ht, he⟩ := addr_of_range (b := rspOf m0 - BitVec.ofNat 64 608) (a := b.1 + BitVec.ofNat 64 j) (n := 608)
      (by omega) (by omega)
    exact hb.not_frame hC hbL hj (o := t) (by omega) he
  · obtain rfl := List.mem_singleton.mp hq
    have hb' : (c.regions g)[7]? = some (b', z') := hb'
    rw [hr7] at hb'
    cases hb'
    dsimp only at h1 h2
    unfold NoWrap at hnw
    obtain ⟨t, ht, he⟩ := addr_of_range (b := x) (a := b.1 + BitVec.ofNat 64 j) (n := z) (by omega) (by omega)
    refine hout t ?_ ?_ he
    · rw [he, toNat_add_ofNat _ _ (by omega)] at h1
      omega
    · rw [he, toNat_add_ofNat _ _ (by omega)] at h2
      omega

end

end

end ProverAsm.Commit.X64.Rows
