module

public import ProverAsm.Bus.X64.Balance.Steps.GroupSort

/-!
# `prove_balance`'s groups: `filled` started

With shape `i`'s pointers sorted by offset (1884, or 1896 with one block), the code starts the group's `filled`
(`vec![group[0].clone()]`, directives 1884 to 1936): `malloc(88)` for its buffer (1886, 1896), then `group[0]`
(region 7) cloned into it (region 8): with terms, their copy in a `__rust_alloc(48 n, 8)` block (1923) by `memcpy`
(1930); without, the dangling buffer `8`. The clone's fields wait in registers and frame slots (`CloneG`) until the
edges out of 1936 write them.

The group's blocks as the leaf builder's model has them (`GBs`): block `t` the model's `bs[t]` at the pointer
`xs[t]`, its terms at `tq t`; they come from the blocks' array (`LBsOf`), the pointers being a permutation of shape
`i`'s blocks' addresses.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt)
open ProverAsm.Contract.Sort (ElemsAt)
open ProverAsm.Model.Sort (stableSort)
open ProverAsm.Model.Bus.Leaves (LeafBlock Term)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (load_usize and_self)

@[expose] public section

variable {bks : List LeafBlock} {i j t e n : Nat}

/-! ## The group's blocks -/

/-- **The group's blocks**, as the model has them: `bs[t]` at the pointer `xs[t]`, its 88 bytes and its terms' in
blocks of `L`, not wrapping; its terms at `tq t`. -/
def GBs (L : List (BitVec 64 × Nat)) (d : DataMem) (xs : List Nat) (bs : List LeafBlock)
    (tq : Nat → BitVec 64) : Prop :=
  bs.length = xs.length ∧ ∀ t (h : t < bs.length),
    LeafBlockAt d (BitVec.ofNat 64 (xs.getD t 0)) (tq t) bs[t] ∧
      InL L (BitVec.ofNat 64 (xs.getD t 0)) 88 ∧ NoWrap (BitVec.ofNat 64 (xs.getD t 0)) 88 ∧
      (0 < bs[t].terms.size → InL L (tq t) (48 * bs[t].terms.size)) ∧ NoWrap (tq t) (48 * bs[t].terms.size)

/-- The group's blocks where memory agrees on the blocks' bytes. -/
theorem GBs.keep {L : List (BitVec 64 × Nat)} {d d' : DataMem} {xs : List Nat} {bs : List LeafBlock}
    {tq : Nat → BitVec 64} (h : GBs L d xs bs tq) (hk : ∀ q, InBlk L q → d'.get? q = d.get? q) :
    GBs L d' xs bs tq := by
  refine ⟨h.1, fun t ht => ?_⟩
  obtain ⟨hlb, hin, hnw, hti, htw⟩ := h.2 t ht
  refine ⟨lb_agree hlb (hin.agree hnw hk) ?_, hin, hnw, hti, htw⟩
  rcases Nat.eq_zero_or_pos bs[t].terms.size with h0 | h0
  · intro _ ho
    rw [h0] at ho
    omega
  · exact (hti h0).agree htw hk

/-- The group's blocks in more blocks. -/
theorem GBs.mono {L L' : List (BitVec 64 × Nat)} {d : DataMem} {xs : List Nat} {bs : List LeafBlock}
    {tq : Nat → BitVec 64} (h : GBs L d xs bs tq) (hL : ∀ x ∈ L, x ∈ L') : GBs L' d xs bs tq := by
  have m : ∀ {b n}, InL L b n → InL L' b n := fun ⟨x, hx, h1, h2⟩ => ⟨x, hL x hx, h1, h2⟩
  exact ⟨h.1, fun t ht => ⟨(h.2 t ht).1, m (h.2 t ht).2.1, (h.2 t ht).2.2.1, fun h0 => m ((h.2 t ht).2.2.2.1 h0),
    (h.2 t ht).2.2.2.2⟩⟩

theorem getD_lt {α : Type} {xs : List α} {t : Nat} (d : α) (h : t < xs.length) : xs.getD t d = xs[t] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- The pointers to blocks of the array at `p`: each the address of one of its first `n` blocks. -/
def PtrsIn (p : BitVec 64) (n : Nat) (xs : List Nat) : Prop := ∀ q ∈ xs, ∃ j < n, q = (off p (88 * j)).toNat

/-- **The group's blocks from the blocks' array**: pointers to its blocks are the model's blocks there. -/
theorem gbs_of {L : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {ks : List (Nat × Nat)}
    (hb : LBsOf L d p ks bks) {xs : List Nat} (hx : PtrsIn p ks.length xs) :
    ∃ bs tq, GBs L d xs bs tq := by
  classical
  obtain ⟨hL, hnw, hks, -, tps, hlb⟩ := hb
  have hn : bks.length = ks.length := by rw [← hks, List.length_map]
  have hJ : ∀ t, ∃ j, t < xs.length → j < ks.length ∧ xs.getD t 0 = (off p (88 * j)).toNat := fun t => by
    by_cases ht : t < xs.length
    · obtain ⟨j, hj, he⟩ := hx _ (getD_lt 0 ht ▸ List.getElem_mem ht)
      exact ⟨j, fun _ => ⟨hj, he⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  let J := fun t => Classical.choose (hJ t)
  have hJs : ∀ t, t < xs.length → J t < ks.length ∧ xs.getD t 0 = (off p (88 * J t)).toNat := fun t =>
    Classical.choose_spec (hJ t)
  refine ⟨(List.range xs.length).map fun t => bks.getD (J t) default, fun t => tps (J t), by simp, fun t ht => ?_⟩
  rw [List.length_map, List.length_range] at ht
  obtain ⟨hj, he⟩ := hJs t ht
  have hj' : J t < bks.length := by omega
  have ex : (List.map (fun t => bks.getD (J t) default) (List.range xs.length))[t] = bks[J t] := by
    rw [List.getElem_map, List.getElem_range, getD_lt default hj']
  rw [ex, he, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨hlbj, hti, htw⟩ := hlb (J t) hj'
  unfold NoWrap at hnw
  obtain ⟨x, hx, h1, h2⟩ := hL
  refine ⟨hlbj, ⟨x, hx, by rw [off_toNat (by omega)]; omega, by rw [off_toNat (by omega)]; omega⟩,
    by unfold NoWrap; rw [off_toNat (by omega)]; omega, hti, htw⟩

/-- Shape `i`'s blocks' addresses are pointers to blocks of the array. -/
theorem ptrsIn_ptrs {p : BitVec 64} {ks : List (Nat × Nat)} {i n : Nat} (hn : n ≤ ks.length) :
    PtrsIn p ks.length (ptrs p (refs ks i n)) := fun q hq => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  exact ⟨j, by have := List.mem_range.mp (List.mem_filter.mp hj).1; omega, rfl⟩

/-- Sorted pointers to blocks of the array are pointers to blocks of the array. -/
theorem PtrsIn.sorted {p : BitVec 64} {n : Nat} {ps xs : List Nat} (h : PtrsIn p n ps) {d : DataMem}
    (hs : OffSorted d xs ps) : PtrsIn p n xs := fun q hq => by
  obtain ⟨key, -, rfl⟩ := hs
  exact h q ((List.mergeSort_perm _ _).mem_iff.mp hq)

/-! ## The group, the model's -/

/-- The elements of `l` that `P` keeps, through their indices. -/
theorem filter_range_getD {α : Type} (l : List α) (d : α) (P : α → Bool) :
    ((List.range l.length).filter fun j => P (l.getD j d)).map (l.getD · d) = l.filter P := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.filter_cons, List.filter_cons, List.filter_map]
    simp only [List.getD_cons_zero, Function.comp_def, List.getD_cons_succ]
    split <;> simp only [List.map_cons, List.map_map, Function.comp_def, List.getD_cons_succ, List.getD_cons_zero, ih]

/-- Shape `i`'s blocks, through their indices `refs`. -/
theorem refs_map {bks : List LeafBlock} {ks : List (Nat × Nat)} (hks : bks.map (fun b => (b.kappa, b.rows)) = ks)
    (i : Nat) : (refs ks i ks.length).map (bks.getD · default) =
      bks.filter fun b ↦ (b.kappa, b.rows) = (shapesOf ks).getD i (0, 0) := by
  have hn : ks.length = bks.length := by rw [← hks, List.length_map]
  rw [← filter_range_getD bks default, refs, hn]
  congr 1
  refine List.filter_congr fun j hj => ?_
  have hj' : j < bks.length := List.mem_range.mp hj
  rw [← hks, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some,
    Option.getD_some, getD_lt default hj']

/-- An index's pointer, as a word. -/
theorem ofNat_ptr (p : BitVec 64) (j : Nat) : BitVec.ofNat 64 (off p (88 * j)).toNat = off p (88 * j) := by
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- Block `j`'s `offset`, the key of its pointer. -/
theorem key_ptr {L : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {ks : List (Nat × Nat)}
    {bks : List LeafBlock} (hb : LBsOf L d p ks bks) {js : List Nat} {key : Nat → Nat}
    (hk : OffKey d (ptrs p js) key) (hjs : ∀ j ∈ js, j < ks.length) :
    ∀ j ∈ js, key (off p (88 * j)).toNat = (bks.getD j default).offset := fun j hj => by
  obtain ⟨-, -, hks, -, tps, hlb⟩ := hb
  have hn : bks.length = ks.length := by rw [← hks, List.length_map]
  have hjl : j < bks.length := by rw [hn]; exact hjs j hj
  have h1 := hk _ (List.mem_map_of_mem hj)
  rw [ofNat_ptr] at h1
  have h2 := (hlb j hjl).1.2.2.1
  rw [getD_lt default hjl]
  have e := (word_of_usizeAt h1).symm.trans (word_of_usizeAt h2)
  have := congrArg BitVec.toNat e
  rwa [toNat_ofNat_lt h1.1, toNat_ofNat_lt h2.1] at this

/-- The key of the blocks' pointers: the word at each block's `offset`. -/
theorem offKey_lbs {L : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {ks : List (Nat × Nat)}
    {bks : List LeafBlock} (hb : LBsOf L d p ks bks) {js : List Nat} (hjs : ∀ j ∈ js, j < ks.length) :
    OffKey d (ptrs p js) (offKey d) := fun q hq => by
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
  obtain ⟨-, -, hks, -, tps, hlb⟩ := hb
  have hn : bks.length = ks.length := by rw [← hks, List.length_map]
  have hjl : j < bks.length := by rw [hn]; exact hjs j hj
  have h2 := (hlb j hjl).1.2.2.1
  rw [ofNat_ptr]
  unfold offKey
  rw [ofNat_ptr, word_of_usizeAt h2, toNat_ofNat_lt h2.1]
  exact h2

/-- **The sorted pointers, the model's sorted blocks**: shape `i`'s pointers stably sorted by offset are the
pointers of indices `js` whose blocks are shape `i`'s sorted by offset (`sortedOf`). -/
theorem sorted_ptrs {L : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {ks : List (Nat × Nat)}
    {bks : List LeafBlock} (hb : LBsOf L d p ks bks) {i : Nat} {xs : List Nat}
    (hsrt : OffSorted d xs (ptrs p (refs ks i ks.length))) :
    ∃ js, xs = ptrs p js ∧ (∀ j ∈ js, j < ks.length) ∧
      js.map (bks.getD · default) = sortedOf bks ((shapesOf ks).getD i (0, 0)) := by
  obtain ⟨key, hk, rfl⟩ := hsrt
  set r := refs ks i ks.length with hr
  have hrl : ∀ j ∈ r, j < ks.length := fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1
  have hkey := key_ptr hb hk hrl
  refine ⟨r.mergeSort fun a b => decide ((bks.getD a default).offset ≤ (bks.getD b default).offset), ?_,
    fun j hj => hrl j ((List.mergeSort_perm _ _).mem_iff.mp hj), ?_⟩
  · exact (List.map_mergeSort (s := fun a b => decide (key a ≤ key b))
      (fun a ha b hb => by simp only [hkey a ha, hkey b hb])).symm
  · rw [List.map_mergeSort (f := fun x => bks.getD x default) (s := fun a b => decide (a.offset ≤ b.offset))
      (fun _ _ _ _ => rfl), refs_map hb.2.2.1 i]
    rfl

/-- **The group's blocks, the model's sorted blocks**: `GBs` with the blocks of the indices `js`. -/
theorem gbs_js {L : List (BitVec 64 × Nat)} {d : DataMem} {p : BitVec 64} {ks : List (Nat × Nat)}
    {bks : List LeafBlock} (hb : LBsOf L d p ks bks) {js : List Nat} (hjs : ∀ j ∈ js, j < ks.length) :
    ∃ tq, GBs L d (ptrs p js) (js.map (bks.getD · default)) tq := by
  obtain ⟨hL, hnw, hks, -, tps, hlb⟩ := hb
  have hn : bks.length = ks.length := by rw [← hks, List.length_map]
  refine ⟨fun t => tps (js.getD t 0), by rw [List.length_map, ptrs_length], fun t ht => ?_⟩
  rw [List.length_map] at ht
  have hjt : js.getD t 0 ∈ js := by rw [getD_lt 0 ht]; exact List.getElem_mem ht
  have hj' : js.getD t 0 < bks.length := by rw [hn]; exact hjs _ hjt
  have ex : (js.map (bks.getD · default))[t] = bks[js.getD t 0] := by
    rw [List.getElem_map, ← getD_lt 0 ht, getD_lt default hj']
  have exs : (ptrs p js).getD t 0 = (off p (88 * js.getD t 0)).toNat := by
    rw [getD_lt 0 (by rw [ptrs_length]; exact ht), getD_lt 0 ht]
    exact List.getElem_map _
  rw [ex, exs, ofNat_ptr]
  obtain ⟨hlbj, hti, htw⟩ := hlb _ hj'
  unfold NoWrap at hnw
  obtain ⟨x, hx, h1, h2⟩ := hL
  refine ⟨hlbj, ⟨x, hx, by rw [off_toNat (by omega)]; omega, by rw [off_toNat (by omega)]; omega⟩,
    by unfold NoWrap; rw [off_toNat (by omega)]; omega, hti, htw⟩

/-! ## The group sorted -/

/-- **The group's blocks, the model's**: past the blocks `Lh` the blocks `T` hold the blocks' array as the model's
`bks` (`LBsOf`), the groups before the model's first `i` (`groupsOf`), and `bs` shape `i`'s blocks sorted by offset
(`sortedOf`). -/
def GLink (bks : List LeafBlock) (L : List (BitVec 64 × Nat)) (d : DataMem) (Lh : List (BitVec 64 × Nat)) (ns : List
    (List LeafBlock))
    (p : BitVec 64) (ks : List (Nat × Nat)) (i : Nat) (bs : List LeafBlock) : Prop :=
  ∃ T, L = Lh ++ T ∧ LBsOf T d p ks bks ∧ ns = groupsOf bks ks i ∧
    bs = sortedOf bks ((shapesOf ks).getD i (0, 0))

/-- `GLink` where memory agrees on the blocks' bytes. -/
theorem GLink.keep {L : List (BitVec 64 × Nat)} {d d' : DataMem} {Lh : List (BitVec 64 × Nat)}
    {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {i : Nat} {bs : List LeafBlock}
    (h : GLink bks L d Lh ns p ks i bs) (hk : ∀ q, InBlk L q →
        d'.get? q = d.get? q) : GLink bks L d' Lh ns p ks i bs := by
  obtain ⟨T, hL, hlb, hns, hbs⟩ := h
  exact ⟨T, hL, hlb.keep fun q hq => hk q (inBlk_sub (fun x hx => by rw [hL]; simp [hx]) hq), hns, hbs⟩

/-- **Shape `i`'s group, the model's blocks** (from 1896): the groups' context and the group's `Vec<&LeafBlock>` at
`160(%rsp)` (ghost 1020) of capacity `cap` holding the pointers `xs`, at least one, to the blocks `bs` (`GBs`),
shape `i`'s blocks of the model sorted by offset (`GLink`). -/
def GS' (bks : List LeafBlock) (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) (w i : Nat)
    (Ln : List (BitVec 64 × Nat)) (ns : List (List LeafBlock)) (p : BitVec 64) (ks : List (Nat × Nat)) (cap : Nat)
    (xs : List Nat) (bs : List LeafBlock) (tq : Nat → BitVec 64) : Prop :=
  GrpV bks L g d w i Ln ns p ks (g 1020) cap xs ∧ GBs L d.dmem xs bs tq ∧
    GLink bks L d.dmem ((g 1020, 8 * cap) :: (Ln ++ [(g 1006, 24 * w)])) ns p ks i bs

/-- The group's blocks: at most `201`, the blocks' bound (`BlkG`). -/
theorem GS'.bs_le {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} (h : GS' bks L g d w i Ln ns p ks cap xs bs tq) :
    bs.length ≤ 201 := by
  obtain ⟨⟨L1, -, hc, -⟩, -, T, -, hlb, -, hbs⟩ := h
  have h1 := hc.len_le
  have h2 : bks.length = ks.length := by rw [← hlb.2.2.1, List.length_map]
  have h3 : bs.length ≤ bks.length := by
    rw [hbs]
    unfold sortedOf
    rw [List.length_mergeSort]
    exact List.length_filter_le _ _
  omega

/-- The group's blocks: each of at most `2 ^ 40` terms, the blocks' bound (`LBsOf`). -/
theorem GS'.terms_le {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} (h : GS' bks L g d w i Ln ns p ks cap xs bs tq) :
    ∀ j < bs.length, (bs.getD j default).terms.size ≤ 2 ^ 40 := fun j hj => by
  obtain ⟨-, -, T, -, hlb, -, hbs⟩ := h
  have hm : bs.getD j default ∈ bs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
    exact List.getElem_mem hj
  have hall : ∀ x ∈ bs, x.terms.size ≤ 2 ^ 40 := fun x hx => by
    rw [hbs] at hx
    unfold sortedOf at hx
    exact hlb.2.2.2.1 _ (List.mem_filter.mp (List.mem_mergeSort.mp hx)).1
  exact hall _ hm

/-- **The group sorted** (from 1884): `GS'`, its capacity at `96(%rsp)` (1012), its length at `608(%rsp)` (1076). -/
def GS (bks : List LeafBlock) (L : List (BitVec 64 × Nat)) (g : Nat → BitVec 64) (d : MachineData) (w i : Nat)
    (Ln : List (BitVec 64 × Nat)) (ns : List (List LeafBlock)) (p : BitVec 64) (ks : List (Nat × Nat)) (cap : Nat)
    (xs : List Nat) (bs : List LeafBlock) (tq : Nat → BitVec 64) : Prop :=
  GS' bks L g d w i Ln ns p ks cap xs bs tq ∧ g 1012 = BitVec.ofNat 64 cap ∧ g 1076 = BitVec.ofNat 64 xs.length

/-- The ghosts `GS'` reads. -/
def gsG' : List Nat := gctxG ++ [1020]

/-- The ghosts the group's facts read. -/
def gsG : List Nat := gsG' ++ [1012, 1076]

theorem gsG'_keep [Kraken.Labels] {A B : Cut2} {Sy : SState} {σl : List (Nat × Sym)} (hσ : sigmaOf A B Sy = σl)
    (h : gsG'.all (fun j => sv σl j == .var j) = true) (env : Env) :
    ∀ j ∈ gsG', gOf (sigmaOf A B Sy) env j = env.vars j := fun j hj => by
  rw [gOf_sv hσ, beq_iff_eq.mp (List.all_eq_true.mp h j hj)]
  rfl

theorem gsG_keep [Kraken.Labels] {A B : Cut2} {Sy : SState} {σl : List (Nat × Sym)} (hσ : sigmaOf A B Sy = σl)
    (h : gsG.all (fun j => sv σl j == .var j) = true) (env : Env) :
    ∀ j ∈ gsG, gOf (sigmaOf A B Sy) env j = env.vars j := fun j hj => by
  rw [gOf_sv hσ, beq_iff_eq.mp (List.all_eq_true.mp h j hj)]
  rfl

/-- `GS'` where the blocks' bytes are kept, the ghosts it reads as they were. -/
theorem GS'.keep {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} (h : GS' bks L g d w i Ln ns p ks cap xs bs tq)
    (hg : ∀ j ∈ gsG', g' j = g j) (hk : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q) :
    GS' bks L g' d' w i Ln ns p ks cap xs bs tq := by
  obtain ⟨hV, hb, hlk⟩ := h
  rw [show g 1020 = g' 1020 from (hg 1020 (by simp [gsG'])).symm] at hV hlk
  rw [show g 1006 = g' 1006 from (hg 1006 (by simp [gsG', gctxG])).symm] at hlk
  exact ⟨hV.keep (fun j hj => hg j (List.mem_append_left _ hj)) hk, hb.keep hk, hlk.keep hk⟩

/-- `GS` where the blocks' bytes are kept, the ghosts it reads as they were. -/
theorem GS.keep {L : List (BitVec 64 × Nat)} {g g' : Nat → BitVec 64} {d d' : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} (h : GS bks L g d w i Ln ns p ks cap xs bs tq)
    (hg : ∀ j ∈ gsG, g' j = g j) (hk : ∀ q, InBlk L q → d'.dmem.get? q = d.dmem.get? q) :
    GS bks L g' d' w i Ln ns p ks cap xs bs tq :=
  ⟨h.1.keep (fun j hj => hg j (List.mem_append_left _ hj)) hk, (hg 1012 (by simp [gsG])).trans h.2.1,
    (hg 1076 (by simp [gsG])).trans h.2.2⟩

/-- The blocks' array's `LeafBlock`s, from the groups' context under the group's buffer. -/
theorem GrpV.lbs {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {b : BitVec 64}
    {cap : Nat} {xs : List Nat} (h : GrpV bks L g d w i Ln ns p ks b cap xs) : LBsOf L d.dmem p ks bks := by
  obtain ⟨L1, hL, ⟨⟨L0, cap0, hL1, -, -, -, -, -, -, -, -, -, hbg⟩, -⟩, -⟩ := h
  exact hbg.2.2.1.mono fun x hx => by rw [hL, hL1]; simp [hx]

/-- The groups' context's model under the group's buffer. -/
theorem GrpV.lbsOf {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {b : BitVec 64}
    {cap : Nat} {xs : List Nat} (h : GrpV bks L g d w i Ln ns p ks b cap xs) :
    ∃ T, L = (b, 8 * cap) :: (Ln ++ [(g 1006, 24 * w)]) ++ T ∧ LBsOf T d.dmem p ks bks ∧
      ns = groupsOf bks ks i := by
  obtain ⟨L1, hL, hC, -⟩ := h
  obtain ⟨T, hLT, hlb, hns⟩ := hC.2.2.2.2.2.2.2.2.2
  exact ⟨T, by rw [hL, hLT]; rfl, hlb, hns⟩

/-- **The group sorted, the model's**: shape `i`'s pointers sorted by offset, their blocks the model's shape `i`'s
sorted (`GLink`). -/
theorem GS'.of_sorted {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} (hV : GrpV bks L g d w i Ln ns p ks (g 1020) cap xs)
    (hsrt : OffSorted d.dmem xs (ptrs p (refs ks i ks.length))) :
    ∃ bs tq, GS' bks L g d w i Ln ns p ks cap xs bs tq := by
  obtain ⟨T, hL, hlb, hns⟩ := hV.lbsOf
  obtain ⟨js, rfl, hjs, hbs⟩ := sorted_ptrs hlb hsrt
  obtain ⟨tq, hb⟩ := gbs_js (hlb.mono (L' := L) fun x hx => by rw [hL]; simp [hx]) hjs
  exact ⟨_, tq, hV, hb, T, hL, hlb, hns, hbs⟩

/-- One pointer, sorted. -/
theorem GrpV.sorted_one {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {b : BitVec 64}
    {cap : Nat} (hV : GrpV bks L g d w i Ln ns p ks b cap (ptrs p (refs ks i ks.length)))
    (h1 : (refs ks i ks.length).length = 1) :
    OffSorted d.dmem (ptrs p (refs ks i ks.length)) (ptrs p (refs ks i ks.length)) := by
  obtain ⟨T, -, hlb, -⟩ := hV.lbsOf
  exact offSorted_one (by rw [ptrs_length, h1]) (offKey_lbs hlb fun j hj => List.mem_range.mp (List.mem_filter.mp hj).1)

/-! ## The clone's fields -/

/-- The word of limb `k` (`0`, `1`, `2`) of `x`. -/
def limbW (x : LeanVM.Parameters.E) : Nat → Nat
  | 0 => x.c0.lane.toNat
  | 1 => x.c1.lane.toNat
  | _ => x.c2.lane.toNat

theorem wordBytes_len (u : UInt64) : (LeanVM.Protocol.KeccakHash.wordBytes u).length = 8 := by
  simp [LeanVM.Protocol.KeccakHash.wordBytes]

theorem limbW_lt (x : LeanVM.Parameters.E) (k : Nat) : limbW x k < 2 ^ 64 := by
  unfold limbW
  split <;> exact UInt64.toNat_lt _

/-- Byte `t` of limb `k` of `x`'s bytes. -/
theorem limb_bytes (x : LeanVM.Parameters.E) {k t : Nat} (hk : k < 3) (ht : t < 8) :
    x.toBytes[8 * k + t]? = (LeanVM.Protocol.KeccakHash.wordBytes (limbW x k).toUInt64)[t]? := by
  have e : x.toBytes = LeanVM.Protocol.KeccakHash.wordBytes x.c0.lane ++
      LeanVM.Protocol.KeccakHash.wordBytes x.c1.lane ++ LeanVM.Protocol.KeccakHash.wordBytes x.c2.lane := rfl
  rw [e]
  have l0 := wordBytes_len x.c0.lane
  have l1 := wordBytes_len x.c1.lane
  interval_cases k
  · rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_left (by omega)]
    simp [limbW, UInt64.ofNat_toNat]
  · rw [List.getElem?_append_left (by simp only [List.length_append]; omega),
      List.getElem?_append_right (by omega), l0]
    simp [limbW, UInt64.ofNat_toNat]
  · rw [List.getElem?_append_right (by simp only [List.length_append]; omega)]
    simp [limbW, UInt64.ofNat_toNat, l0, l1]

/-- An `E`'s bytes are its three limbs' words. -/
theorem e_usize {d : DataMem} {a : BitVec 64} {x : LeanVM.Parameters.E} (h : BytesAt d a x.toBytes) {k : Nat}
    (hk : k < 3) : UsizeAt d (off a (8 * k)) (limbW x k) := by
  refine ⟨limbW_lt x k, fun t ht => ?_⟩
  have hl : t < 8 := by rw [wordBytes_len] at ht; exact ht
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, h (8 * k + t) (by rw [LayoutTables.E_toBytes_length]; omega),
    ← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem, limb_bytes x hk hl]

/-- An `E`'s bytes, from its three limbs' words. -/
theorem usize_e {d : DataMem} {a : BitVec 64} {x : LeanVM.Parameters.E}
    (h : ∀ k < 3, UsizeAt d (off a (8 * k)) (limbW x k)) : BytesAt d a x.toBytes := fun t ht => by
  rw [LayoutTables.E_toBytes_length] at ht
  have hk := (h (t / 8) (by omega)).2 (t % 8) (by rw [wordBytes_len]; omega)
  rw [off, BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (t / 8) + t % 8 = t by omega,
    ← List.getElem?_eq_getElem] at hk
  rw [hk, ← List.getElem?_eq_getElem, ← limb_bytes x (by omega) (by omega), show 8 * (t / 8) + t % 8 = t by omega]


/-! ## The facts -/

/-- **The clone's fields** in frame slots (1923 to 1931): `rows` (ghost 1002), the terms' count `n` (1008), `side`,
`offset`, `kappa` (1009 to 1011), `const_part`'s limbs (1034 to 1036). -/
def CloneG (g : Nat → BitVec 64) (b : LeafBlock) : Prop :=
  g 1002 = BitVec.ofNat 64 b.rows ∧ g 1008 = BitVec.ofNat 64 b.terms.size ∧ g 1009 = BitVec.ofNat 64 b.side ∧
    g 1010 = BitVec.ofNat 64 b.offset ∧ g 1011 = BitVec.ofNat 64 b.kappa ∧
    g 1034 = BitVec.ofNat 64 (limbW b.constPart 0) ∧ g 1035 = BitVec.ofNat 64 (limbW b.constPart 1) ∧
    g 1036 = BitVec.ofNat 64 (limbW b.constPart 2)

/-- **`filled`'s `malloc(88)`** (1886), the group sorted: the size in RDI (ghost 31). -/
def Q1886 (bks : List LeafBlock) (i : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq, GS bks L g d w i Ln ns p ks cap xs bs tq ∧ g 31 = BitVec.ofNat 64 88

/-- **After it** (1887): its result in RAX (ghost 31), the newest block unless null, 8-aligned. -/
def Q1887 (bks : List LeafBlock) (i : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq L1, L = got (g 31) 88 ++ L1 ∧ GS bks L1 g d w i Ln ns p ks cap xs bs tq ∧
    (g 31).toNat % 8 = 0

/-- **`group[0]`'s slot** (1891): region 7 (ghost 111) at the group's buffer; `filled`'s buffer in RBX (31), the
newest block. -/
def Q1891 (bks : List LeafBlock) (i : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq L1, L = (g 31, 88) :: L1 ∧ GS bks L1 g d w i Ln ns p ks cap xs bs tq ∧
    (g 31).toNat % 8 = 0 ∧ g 111 = g 1020

/-- **After `malloc(88)` with one block** (1897): its result in RAX (31), the newest block unless null; block `j`
in R15 (32); the group's `Vec` of capacity 4. -/
def Q1897 (bks : List LeafBlock) (i : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks xs bs tq L1, L = got (g 31) 88 ++ L1 ∧ GS' bks L1 g d w i Ln ns p ks 4 xs bs tq ∧ xs.length = 1 ∧
    (g 31).toNat % 8 = 0 ∧ g 32 = BitVec.ofNat 64 (xs.getD 0 0)

/-- **`group[0]` and `filled`'s buffer** (1904): region 7 (ghost 100) at `group[0]`, region 8 (112) `filled`'s
buffer, the newest block. -/
def Q1904 (bks : List LeafBlock) (i : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq L1, L = (g 112, 88) :: L1 ∧ GS bks L1 g d w i Ln ns p ks cap xs bs tq ∧
    (g 112).toNat % 8 = 0 ∧ g 100 = BitVec.ofNat 64 (xs.getD 0 0)

/-- `group[0]`'s terms' copy, `__rust_alloc(48 n, 8)` (1923): the size in RDI (32), the alignment in RSI (31); the
terms' buffer in RBP (33), `48 n` in R12 (34), `n` in R13 (35); the clone's fields in frame slots. -/
def Q1923 (bks : List LeafBlock) (i : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq L1, L = (g 112, 88) :: L1 ∧ GS bks L1 g d w i Ln ns p ks cap xs bs tq ∧
    (g 112).toNat % 8 = 0 ∧ g 100 = BitVec.ofNat 64 (xs.getD 0 0) ∧ 0 < (bs.getD 0 default).terms.size ∧
    g 31 = BitVec.ofNat 64 8 ∧ g 32 = BitVec.ofNat 64 (48 * (bs.getD 0 default).terms.size) ∧ g 33 = tq 0 ∧
    g 34 = BitVec.ofNat 64 (48 * (bs.getD 0 default).terms.size) ∧
    g 35 = BitVec.ofNat 64 (bs.getD 0 default).terms.size ∧ CloneG g (bs.getD 0 default)

/-- **After it** (1924): its result in RAX (31), the newest block unless null; the terms' buffer in RBP (32), `48 n`
in R12 (33), `n` in R13 (34). -/
def Q1924 (bks : List LeafBlock) (i : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq L1, L = got (g 31) (48 * (bs.getD 0 default).terms.size) ++ (g 112, 88) :: L1 ∧
    GS bks L1 g d w i Ln ns p ks cap xs bs tq ∧ (g 112).toNat % 8 = 0 ∧ g 100 = BitVec.ofNat 64 (xs.getD 0 0) ∧
    0 < (bs.getD 0 default).terms.size ∧ (g 31).toNat % 8 = 0 ∧ g 32 = tq 0 ∧
    g 33 = BitVec.ofNat 64 (48 * (bs.getD 0 default).terms.size) ∧
    g 34 = BitVec.ofNat 64 (bs.getD 0 default).terms.size ∧ CloneG g (bs.getD 0 default)

/-- **`memcpy(new, terms, 48 n)`** (1930): the new buffer in RDI (33) and R14 (35), the newest block; the terms' buffer
in RSI (32), `48 n` in RDX (31), `n` in R13 (34). -/
def Q1930 (bks : List LeafBlock) (i : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq L1, L = (g 33, 48 * (bs.getD 0 default).terms.size) :: (g 112, 88) :: L1 ∧
    GS bks L1 g d w i Ln ns p ks cap xs bs tq ∧ (g 112).toNat % 8 = 0 ∧ g 100 = BitVec.ofNat 64 (xs.getD 0 0) ∧
    0 < (bs.getD 0 default).terms.size ∧ g 33 ≠ 0 ∧ (g 33).toNat % 8 = 0 ∧ g 35 = g 33 ∧ g 32 = tq 0 ∧
    g 31 = BitVec.ofNat 64 (48 * (bs.getD 0 default).terms.size) ∧
    g 34 = BitVec.ofNat 64 (bs.getD 0 default).terms.size ∧ CloneG g (bs.getD 0 default)

/-- `bs[0]`'s terms at `tp`. -/
def TermsCopy (d : DataMem) (tp : BitVec 64) (b : LeafBlock) : Prop :=
  ∀ t (h : t < b.terms.size), TermAt d (off tp (48 * t)) b.terms[t]

/-- **The terms copied** (1931): the copy in R14 (32), the newest block; `n` in R13 (31). -/
def Q1931 (bks : List LeafBlock) (i : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq L1, L = (g 32, 48 * (bs.getD 0 default).terms.size) :: (g 112, 88) :: L1 ∧
    GS bks L1 g d w i Ln ns p ks cap xs bs tq ∧ (g 112).toNat % 8 = 0 ∧ g 100 = BitVec.ofNat 64 (xs.getD 0 0) ∧
    0 < (bs.getD 0 default).terms.size ∧ g 32 ≠ 0 ∧ (g 32).toNat % 8 = 0 ∧
    g 31 = BitVec.ofNat 64 (bs.getD 0 default).terms.size ∧ TermsCopy d.dmem (g 32) (bs.getD 0 default) ∧
    CloneG g (bs.getD 0 default)

/-- **The clone's terms**: `n` of them, at `tp` in the block `Lt`, a copy of `b`'s; the dangling `8` without. -/
def CloneT (d : DataMem) (Lt : List (BitVec 64 × Nat)) (tp : BitVec 64) (b : LeafBlock) : Prop :=
  (b.terms.size = 0 ∧ Lt = [] ∧ tp = BitVec.ofNat 64 8) ∨
    (0 < b.terms.size ∧ Lt = [(tp, 48 * b.terms.size)] ∧ tp ≠ 0 ∧ tp.toNat % 8 = 0 ∧ TermsCopy d tp b)

/-- **The clone ready** (1936): its terms' buffer (ghost 33) and count (32, 60) (`CloneT`), `rows` (31), `side`,
`offset`, `kappa` (61 to 63), `const_part`'s limbs (1034 to 1036). -/
def Q1936 (bks : List LeafBlock) (i : Nat) :
    RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w Ln ns p ks cap xs bs tq Lt L1, L = Lt ++ (g 112, 88) :: L1 ∧ GS bks L1 g d w i Ln ns p ks cap xs bs tq ∧
    (g 112).toNat % 8 = 0 ∧ g 100 = BitVec.ofNat 64 (xs.getD 0 0) ∧ CloneT d.dmem Lt (g 33) (bs.getD 0 default) ∧
    g 31 = BitVec.ofNat 64 (bs.getD 0 default).rows ∧ g 32 = BitVec.ofNat 64 (bs.getD 0 default).terms.size ∧
    g 60 = BitVec.ofNat 64 (bs.getD 0 default).terms.size ∧ g 61 = BitVec.ofNat 64 (bs.getD 0 default).side ∧
    g 62 = BitVec.ofNat 64 (bs.getD 0 default).offset ∧ g 63 = BitVec.ofNat 64 (bs.getD 0 default).kappa ∧
    g 1034 = BitVec.ofNat 64 (limbW (bs.getD 0 default).constPart 0) ∧
    g 1035 = BitVec.ofNat 64 (limbW (bs.getD 0 default).constPart 1) ∧
    g 1036 = BitVec.ofNat 64 (limbW (bs.getD 0 default).constPart 2)

/-! ## Steps -/

/-- A range in a block of `L1` is apart from a block apart from each of `L1`'s. -/
theorem apart_inL {L1 : List (BitVec 64 × Nat)} {y : BitVec 64 × Nat} (hp : ∀ x ∈ L1, Apart y.1 y.2 x.1 x.2)
    {b : BitVec 64} {n : Nat} (hin : InL L1 b n) : Apart y.1 y.2 b n := by
  obtain ⟨x, hx, h1, h2⟩ := hin
  have := hp x hx
  unfold Apart at this ⊢
  omega

theorem Apart.symm' {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at h ⊢
  omega

/-- Regions 7 and 8 of a cut with `rsF` then two regions. -/
theorem region78 {B : Cut2} {j1 n1 j2 n2 : Nat} (hrs : B.rs = rsF ++ [(j1, n1), (j2, n2)]) (g : Nat → BitVec 64) :
    (B.regions g)[7]? = some (g j1, n1) ∧ (B.regions g)[8]? = some (g j2, n2) := by
  rw [Cut.regions_get, Cut.regions_get, hrs, rsF_eq]
  exact ⟨rfl, rfl⟩

/-- A cut with `rsF` and two regions: its regions from 7 on are 7 and 8. -/
theorem only78 {B : Cut2} (hlen : B.rs.length = 9) {g : Nat → BitVec 64} {r : Nat} {b : BitVec 64} {n : Nat}
    (h7 : 7 ≤ r) (hb : (B.regions g)[r]? = some (b, n)) : r = 7 ∨ r = 8 := by
  rw [Cut.regions_get] at hb
  refine Classical.byContradiction fun hc => ?_
  rw [List.getElem?_eq_none (by omega)] at hb
  cases hb

/-- **Regions 7 and 8** of a cut with `rsF` then `(j7, 88)`, `(j8, 88)`: region 8 a block of `L` after the blocks
`Lt`, region 7 in a block of `L1`, the rest of `L`: each within a block of `L`, the two apart. -/
theorem regs78 {B : Cut2} {j7 j8 : Nat} (hrs : B.rs = rsF ++ [(j7, 88), (j8, 88)]) {g : Nat → BitVec 64}
    {L Lt L1 : List (BitVec 64 × Nat)} (hL : L = Lt ++ (g j8, 88) :: L1)
    (hpr : L.Pairwise (fun x y => Apart x.1 x.2 y.1 y.2)) (hin : InL L1 (g j7) 88) :
    (∀ r b n, 7 ≤ r → (B.regions g)[r]? = some (b, n) →
      ∃ x ∈ L, x.1.toNat ≤ b.toNat ∧ b.toNat + n ≤ x.1.toNat + x.2) ∧
    (∀ r r2 b n b2 n2, 7 ≤ r → 7 ≤ r2 → r ≠ r2 → (B.regions g)[r]? = some (b, n) →
      (B.regions g)[r2]? = some (b2, n2) → (r ∉ B.ro ∨ r2 ∉ B.ro) → Apart b n b2 n2) := by
  have hlen : B.rs.length = 9 := by rw [hrs]; rfl
  obtain ⟨e7, e8⟩ := region78 hrs g
  have hpr' : ((g j8, 88) :: L1).Pairwise (fun x y => Apart x.1 x.2 y.1 y.2) := by
    rw [hL] at hpr
    exact hpr.sublist (List.sublist_append_right _ _)
  rw [List.pairwise_cons] at hpr'
  have hap := apart_inL (y := (g j8, 88)) hpr'.1 hin
  refine ⟨fun r b n h7 hb => ?_, fun r r2 b n b2 n2 h7 h72 hne hb1 hb2 _ => ?_⟩
  · rcases only78 hlen h7 hb with rfl | rfl
    · rw [e7, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨x, hx, hx1, hx2⟩ := hin
      exact ⟨x, by rw [hL]; simp [hx], hx1, hx2⟩
    · rw [e8, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact ⟨(g j8, 88), by rw [hL]; simp, Nat.le_refl _, Nat.le_refl _⟩
  · rcases only78 hlen h7 hb1 with rfl | rfl <;> rcases only78 hlen h72 hb2 with rfl | rfl
    · exact absurd rfl hne
    · rw [e7, Option.some.injEq, Prod.mk.injEq] at hb1
      rw [e8, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb1
      obtain ⟨rfl, rfl⟩ := hb2
      exact Apart.symm' hap
    · rw [e8, Option.some.injEq, Prod.mk.injEq] at hb1
      rw [e7, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb1
      obtain ⟨rfl, rfl⟩ := hb2
      exact hap
    · exact absurd rfl hne

/-- `48 x`, as the code computes it. -/
theorem nbytes_eval [Kraken.Labels] {env : Env} {x : Sym} {n : Nat} (hx : x.eval env = BitVec.ofNat 64 n)
    (hn : 48 * n < 2 ^ 64) :
    (nbytes x).eval env = BitVec.ofNat 64 (48 * n) := by
  show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (x.eval env) (BitVec.ofNat 64 4))
    (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (x.eval env) (BitVec.ofNat 64 4)) (BitVec.ofNat 64 2)) = _
  have hs : BinOp.apply .shl .W64 (x.eval env) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * n) := by
    rw [hx, shl4_ofNat (by omega)]
  rw [hs, ProverAsm.Bus.X64.LayoutOf.DyingNext.add_eq, ProverAsm.Bus.X64.LayoutOf.DyingNext.mul_eq,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  congr 1
  omega

/-- **A `LeafBlock`'s fields, loaded** through region `r` at it. -/
theorem lb_loads [Kraken.Labels] {env : Env} {r : Nat} {tp : BitVec 64} {b : LeafBlock}
    (h : LeafBlockAt env.mem0 (env.base r) tp b) :
    env.load r 8 8 = tp ∧ env.load r 16 8 = BitVec.ofNat 64 b.terms.size ∧
      env.load r 24 8 = BitVec.ofNat 64 b.side ∧ env.load r 32 8 = BitVec.ofNat 64 b.offset ∧
      env.load r 40 8 = BitVec.ofNat 64 b.kappa ∧ env.load r 48 8 = BitVec.ofNat 64 b.rows ∧
      env.load r 56 8 = BitVec.ofNat 64 (limbW b.constPart 0) ∧
      env.load r 64 8 = BitVec.ofNat 64 (limbW b.constPart 1) ∧
      env.load r 72 8 = BitVec.ofNat 64 (limbW b.constPart 2) := by
  obtain ⟨⟨⟨cap, -, htp, hn, -⟩, -⟩, h24, h32, h40, h48, hcp, -⟩ := h
  have hc : ∀ k < 3, UsizeAt env.mem0 (env.base r + BitVec.ofNat 64 (56 + 8 * k)) (limbW b.constPart k) :=
    fun k hk => by rw [← off, ← off_off]; exact e_usize hcp hk
  refine ⟨?_, load_usize hn, load_usize h24, load_usize h32, load_usize h40, load_usize h48,
      load_usize (hc 0 (by decide)),
    load_usize (hc 1 (by decide)), load_usize (hc 2 (by decide))⟩
  rw [load_usize htp, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A condition `x & x = 0`: `x` is zero. -/
theorem c_and_eq [Kraken.Labels] {env : Env} {v : Sym} (h : (Sym.bin .and .W64 v v).eval env = (Sym.lit 0).eval env) :
    v.eval env = 0 := by
  have e : (Sym.bin .and .W64 v v).eval env = v.eval env := and_self _
  rw [e] at h
  exact h

/-- `group[0]`, the model's, in the group's facts. -/
theorem GS.first {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {cap : Nat}
    {xs : List Nat} {bs : List LeafBlock} {tq : Nat → BitVec 64} (h : GS' bks L g d w i Ln ns p ks cap xs bs tq) :
    LeafBlockAt d.dmem (BitVec.ofNat 64 (xs.getD 0 0)) (tq 0) (bs.getD 0 default) ∧
      InL L (BitVec.ofNat 64 (xs.getD 0 0)) 88 ∧
      (0 < (bs.getD 0 default).terms.size → InL L (tq 0) (48 * (bs.getD 0 default).terms.size)) ∧
      NoWrap (tq 0) (48 * (bs.getD 0 default).terms.size) := by
  obtain ⟨hV, hb, -⟩ := h
  have h0 : 0 < bs.length := by
    obtain ⟨-, -, -, h0', -⟩ := hV
    rw [hb.1]
    exact h0'
  obtain ⟨hlb, hin, -, hti, htw⟩ := hb.2 0 h0
  rw [getD_lt default h0]
  exact ⟨hlb, hin, hti, htw⟩

/-- The group's buffer holds `group[0]`'s address first. -/
theorem GrpV.first {L : List (BitVec 64 × Nat)} {g : Nat → BitVec 64} {d : MachineData} {w i : Nat}
    {Ln : List (BitVec 64 × Nat)} {ns : List (List LeafBlock)} {p : BitVec 64} {ks : List (Nat × Nat)} {b : BitVec 64}
    {cap : Nat} {xs : List Nat} (h : GrpV bks L g d w i Ln ns p ks b cap xs) :
    UsizeAt d.dmem b (xs.getD 0 0) := by
  obtain ⟨-, -, -, h0, -, -, -, he⟩ := h
  have := he 0 h0
  rw [Nat.mul_zero, off, BitVec.add_zero] at this
  rwa [getD_lt 0 h0]

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **The group sorted, as the model has it** (1884 to 1886): the pointers' blocks from the blocks' array. -/
theorem e1884_1886 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1884 (BaseB rt S σ0 m0 a c1884 (Q1884 bks i)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1884 (.edge c1886 7 (some [(31, .lit 88)]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1884.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1886 (BaseB rt S σ0 m0 a c1886 (Q1886 bks i))
      (gOf (sigmaOf c1884 c1886 lf.S) (c1884.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c1886.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1886.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1886.rs.length - 7)).all c1886.born.contains = true := by decide
  have hbd : c1886.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, ⟨hV, h12, h76⟩, hsrt⟩ := hq
  obtain ⟨bs, tq, hG⟩ := GS'.of_sorted hV hsrt
  have hg := gsG_keep hσ (by decide) (c1884.envAt k g st.data)
  exact ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq,
    GS.keep ⟨hG, h12, h76⟩ hg hk, by rw [hσ]; rfl⟩

omit [Host] in
/-- A call's ghosts with `σ := []` and the result in RAX at `j`: the others as they were. -/
theorem gC_nil_rax [Kraken.Labels] {A B : Cut2} {Sy : SState} (hσ : sigmaOf A B Sy (exOf [(.rax, 31)] []) = [])
    (env : Env) (d : MachineData) {j : Nat} (hj : j ≠ 31) :
    gC (sigmaOf A B Sy (exOf [(.rax, 31)] [])) [(.rax, 31)] [] env d j = env.vars j := by
  have e : ([(Reg64.rax, 31)] : List (Reg64 × Nat)).find? (fun q => q.2 == j) = none := by
    simp only [List.find?, beq_false_of_ne (Ne.symm hj)]
  unfold gC
  rw [e, hσ]
  rfl

/-- **`filled`'s `malloc(88)`** (from a cut `A` with the frame's regions, to `B`): the group's facts `GS'` and `R` on
ghosts other than 31 kept, the result the newest block, 8-aligned. -/
theorem e_m88 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr)
    {A B : Cut2} {Q : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hrsA : A.rs = rsF ++ []) (hlabA : A.labels = labsF) (hrs : B.rs = rsF ++ [])
    (hbd : B.bounds = alignF ++ []) (hal : B.aliases = []) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) A (BaseB rt S σ0 m0 a A Q) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk A (.callTo
      { B := B, p := 7, res := [(.rax, 31)], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 31)] }) lf = true)
    {st1 : MachineState} (hl : lf.Holds (A.envAt k g st.data) k st1) (hstop : lf.stop = .call "malloc" B.i)
    (h31 : ∀ σ L, Q σ L g st.data → g 31 = BitVec.ofNat 64 88)
    {Q' : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop}
    (hQ : ∀ σ σ1 L (g' : Nat → BitVec 64) (d' : MachineData), Q σ L g st.data → (∀ j, j ≠ 31 → g' j = g j) →
      (∀ q, InBlk L q → d'.dmem.get? q = st.data.dmem.get? q) → (g' 31).toNat % 8 = 0 →
      Q' σ1 (got (g' 31) 88 ++ L) g' d') :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) B
      (BaseB rt S σ0 m0 a B Q') g' st2 (rtRel σ0.own)) st1 := by
  have hS : fsz ≤ S := by omega
  have hσ := leafOk_call_sigma rfl hok
  have hws := leafOk_call_ws rfl hok
  have hlen : B.rs.length = 7 := by rw [hrs]; rfl
  have hpos : B.rs.all (0 < ·.2) = true := by rw [hrs, rsF_eq]; decide
  have hborn : (List.range' 7 (B.rs.length - 7)).all B.born.contains = true := by rw [hlen]; rfl
  obtain ⟨-, -, σa, La, -, -, hqa⟩ := hA.p
  have h88 := h31 σa La hqa
  have hrdi : (reg st1.data .rdi).toNat = 88 := by
    rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ (leafOk_call_arg hok (r := .rdi) (v := .var 31) (by simp))]
    show (g 31).toNat = 88
    rw [h88]
    rfl
  refine (alloc_stepB h hSr hA hrsA hlabA hok hl hstop rfl rfl hrs hpos hborn hbd
    (Pc := fun σ m => RtPre rt Sr σ m ∧ 0 < (reg m .rdi).toNat ∧ m.df = false)
    (Qc := fun σ m m' => (∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false)
    (fun σ => hmal σ) (fun _ h1 h2 => ⟨h1, by rw [hrdi]; decide, h2⟩) (n := 88) (by decide)
    (al := MallocAligned 88) (fun _ _ hq => by rw [hrdi] at hq; exact hq) ?_).mono fun _ h => ⟨_, h⟩
  intro st2 σ σ1 L hs1 hreg hq hs2 hkeep hal8
  have hk0 := blk_kept h hS hA hreg hs1.2.2.1 hl.1 (leafOk_call_within hok) (limOk_of (leafOk_call_low hok).1)
    (by unfold limOf; rw [hws]; rfl)
  have hσ' : sigmaOf A B lf.S (exOf [(.rax, 31)] []) = [] := hσ
  have hr := gC_rax (sigmaOf A B lf.S (exOf [(.rax, 31)] [])) 31 (A.envAt k g st.data) st2.data
  refine ⟨fun r b n h7 hb => (no_new hlen h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new hlen h7 hb).elim,
    (fun _ hq => by rw [hal] at hq; cases hq), (fun _ hq => by cases hq), ?_⟩
  show Q' σ1 (got (reg st2.data .rax) 88 ++ L) (gC (sigmaOf A B lf.S (exOf [(.rax, 31)] [])) [(.rax, 31)] []
    (A.envAt k g st.data) st2.data) st2.data
  rw [← hr]
  refine hQ σ σ1 L _ _ hq (fun j hj => gC_nil_rax hσ' _ _ hj) (fun q hq => (hkeep q hq).trans (hk0 q hq)) ?_
  rw [hr]
  by_cases h0 : reg st2.data .rax = 0
  · rw [h0]; rfl
  · exact hal8 h0 3 (by decide) (by decide)

/-- **`filled`'s `malloc(88)`** (1886 to 1887). -/
theorem e1886_1887 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1886 (BaseB rt S σ0 m0 a c1886 (Q1886 bks i)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1886 (.callTo
      { B := c1887, p := 7, res := [(.rax, 31)], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 31)] }) lf = true)
    {st1 : MachineState} (hl : lf.Holds (c1886.envAt k g st.data) k st1) (hstop : lf.stop = .call "malloc" 1887) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1887
      (BaseB rt S σ0 m0 a c1887 (Q1887 bks i)) g' st2 (rtRel σ0.own)) st1 :=
  e_m88 (A := c1886) (B := c1887) h hSr hmal (List.append_nil _).symm rfl (List.append_nil _).symm (List.append_nil
      _).symm rfl hA hok hl hstop
    (fun _ _ hq => by obtain ⟨_, _, _, _, _, _, _, _, _, _, h31⟩ := hq; exact h31)
    fun _ _ L g' d' hq hg hk h8 => by
      obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, hG, -⟩ := hq
      exact ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, L, rfl,
        hG.keep (fun j hj => hg j (by simp [gsG, gsG', gctxG] at hj; omega)) hk, h8⟩

/-- **`filled`'s `malloc(88)` with one block** (1896 to 1897): the block's model. -/
theorem e1896_1897 (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1896 (BaseB rt S σ0 m0 a c1896 (Q1896 bks i)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1896 (.callTo
      { B := c1897, p := 7, res := [(.rax, 31)], σ := some [], ws := some [⟨0, 0, 8, .retAddr⟩],
        args := [(.rdi, .var 31)] }) lf = true)
    {st1 : MachineState} (hl : lf.Holds (c1896.envAt k g st.data) k st1) (hstop : lf.stop = .call "malloc" 1897) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1897
      (BaseB rt S σ0 m0 a c1897 (Q1897 bks i)) g' st2 (rtRel σ0.own)) st1 :=
  e_m88 (A := c1896) (B := c1897) h hSr hmal (List.append_nil _).symm rfl (List.append_nil _).symm (List.append_nil
      _).symm rfl hA hok hl hstop
    (fun _ _ hq => by obtain ⟨_, _, _, _, _, _, _, _, h31, _⟩ := hq; exact h31)
    fun _ _ L g' d' hq hg hk h8 => by
      obtain ⟨w, Ln, ns, p, ks, j, hV, hr, -, h32⟩ := hq
      obtain ⟨bs, tq, hG0⟩ := GS'.of_sorted hV (hV.sorted_one (by rw [hr]; rfl))
      have hG : GS' bks L g' d' w i Ln ns p ks 4 _ bs tq :=
        GS'.keep hG0 (fun j hj => hg j (by simp [gsG', gctxG] at hj; omega)) hk
      refine ⟨w, Ln, ns, p, ks, _, bs, tq, L, rfl, hG, by rw [ptrs_length, hr]; rfl, h8, ?_⟩
      rw [hg 32 (by decide), h32, hr]
      exact (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] :
        off p (88 * j) = BitVec.ofNat 64 (off p (88 * j)).toNat)


/-- **`filled`'s buffer nonnull** (1887 to 1891): `group[0]`'s slot read next. -/
theorem e1887_1891 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1887 (BaseB rt S σ0 m0 a c1887 (Q1887 bks i)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1887 (.edge c1891 7 (some [(111, .var 1020)]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1887.envAt k g st.data) k st') (hnz : g 31 ≠ 0) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1891 (BaseB rt S σ0 m0 a c1891 (Q1891 bks i))
      (gOf (sigmaOf c1887 c1891 lf.S) (c1887.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c1891.rs = rsF ++ [(111, 8)] := rfl
  have hpos : c1891.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1891.rs.length - 7)).all c1891.born.contains = true := by decide
  have hbd : c1891.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, L1, hL, hG, h8⟩ := hq
  have hgot : got (g 31) 88 = [(g 31, 88)] := by unfold got; split <;> simp_all
  rw [hgot, List.singleton_append] at hL
  set g' := gOf (sigmaOf c1887 c1891 lf.S) (c1887.envAt k g st.data) with hg'
  have hgs := gsG_keep hσ (by decide) (c1887.envAt k g st.data)
  have g111 : g' 111 = g 1020 := by rw [hg', hσ]; rfl
  have hG' := hG.keep hgs fun q hq => hk q (by rw [hL]; exact InBlk.cons hq _)
  refine ⟨fun r b n h7 hb => ?_, fun r r2 _ _ _ _ h7 h72 hne hb hb2 _ =>
      absurd ((only7 rfl h7 hb).trans (only7 rfl h72 hb2).symm) hne, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, L1,
    by rw [show g' 31 = g 31 by rw [hg', hσ]; rfl]; exact hL, hG',
    by rw [show g' 31 = g 31 by rw [hg', hσ]; rfl]; exact h8, by rw [g111]; exact (hgs 1020 (by simp [gsG, gsG'])).symm⟩
  obtain rfl := only7 rfl h7 hb
  rw [region7 rfl, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  obtain ⟨hV, -⟩ := hG.1
  obtain ⟨L2, hL1, -, h0, hle, -⟩ := hV
  exact ⟨(g 1020, 8 * cap), by rw [hL, hL1]; simp, by rw [g111], by rw [g111]; dsimp only; omega⟩

/-- **`group[0]` read** (1891 to 1904): its address from the group's buffer; `filled`'s buffer region 8. -/
theorem e1891_1904 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1891 (BaseB rt S σ0 m0 a c1891 (Q1891 bks i)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1891 (.edge c1904 7 (some [(112, .var 31), (100, .load 7 0 8)]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1891.envAt k g st.data) k st') :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1904 (BaseB rt S σ0 m0 a c1904 (Q1904 bks i))
      (gOf (sigmaOf c1891 c1904 lf.S) (c1891.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1891.rs = rsF ++ [(111, 8)] := rfl
  have hrs : c1904.rs = rsF ++ [(100, 88), (112, 88)] := rfl
  have hpos : c1904.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1904.rs.length - 7)).all c1904.born.contains = true := by decide
  have hbd : c1904.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, L1, hL, hG, h8, h111⟩ := hq
  set g' := gOf (sigmaOf c1891 c1904 lf.S) (c1891.envAt k g st.data) with hg'
  have hgs := gsG_keep hσ (by decide) (c1891.envAt k g st.data)
  have hG' := hG.keep hgs fun q hq => hk q (by rw [hL]; exact InBlk.cons hq _)
  have hb7 : (c1891.envAt k g st.data).base 7 = g 1020 := by rw [Env.base_eq (region7 rfl g), h111]
  have g100 : g' 100 = BitVec.ofNat 64 (xs.getD 0 0) := by
    rw [hg', hσ]
    show (c1891.envAt k g st.data).load 7 0 8 = _
    exact load_usize (by rw [hb7, BitVec.add_zero]; exact hG.1.1.first)
  have g112 : g' 112 = g 31 := by rw [hg', hσ]; rfl
  have hb := hG.1.2.1
  have h0 : 0 < bs.length := by
    obtain ⟨hV, -⟩ := hG.1
    obtain ⟨-, -, -, h0', -⟩ := hV
    rw [hb.1]
    exact h0'
  obtain ⟨-, hin0, -, -, -⟩ := hb.2 0 h0
  rw [getD_lt 0 (hb.1 ▸ h0)] at hin0
  have hpr := hs'.2.2.1.1
  rw [hL, List.pairwise_cons] at hpr
  have hap : Apart (g 31) 88 (BitVec.ofNat 64 (xs.getD 0 0)) 88 := by
    rw [getD_lt 0 (hb.1 ▸ h0)]
    exact apart_inL (y := (g 31, 88)) hpr.1 hin0
  refine ⟨fun r b n h7 hb' => ?_, fun r r2 b n b2 n2 h7 h72 hne hb1 hb2 _ => ?_, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, L1, by rw [g112]; exact hL, hG',
    by rw [g112]; exact h8, g100⟩
  · obtain ⟨e7, e8⟩ := region78 hrs g'
    rcases only78 rfl h7 hb' with rfl | rfl
    · rw [e7, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      obtain ⟨x, hx, hx1, hx2⟩ := hin0
      exact ⟨x, by rw [hL]; exact List.mem_cons_of_mem _ hx, by rw [g100, getD_lt 0 (hb.1 ▸ h0)]; exact hx1,
        by rw [g100, getD_lt 0 (hb.1 ▸ h0)]; exact hx2⟩
    · rw [e8, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨(g 31, 88), by rw [hL]; exact List.mem_cons_self, by rw [g112], by rw [g112]⟩
  · obtain ⟨e7, e8⟩ := region78 hrs g'
    rcases only78 rfl h7 hb1 with rfl | rfl <;> rcases only78 rfl h72 hb2 with rfl | rfl
    · exact absurd rfl hne
    · rw [e7, Option.some.injEq, Prod.mk.injEq] at hb1
      rw [e8, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb1
      obtain ⟨rfl, rfl⟩ := hb2
      rw [g100, g112]
      exact Apart.symm' hap
    · rw [e8, Option.some.injEq, Prod.mk.injEq] at hb1
      rw [e7, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb1
      obtain ⟨rfl, rfl⟩ := hb2
      rw [g100, g112]
      exact hap
    · exact absurd rfl hne

/-- **`filled`'s buffer nonnull, one block** (1897 to 1904): the group's `Vec` of capacity 4 and length 1 in its
slots; `group[0]` block `j`. -/
theorem e1897_1904 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1897 (BaseB rt S σ0 m0 a c1897 (Q1897 bks i)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1897 (.edge c1904 7 (some [(112, .var 31), (100, .var 32), (1012, .lit 4),
      (1076, .lit 1)]) (some [⟨0, 104, 8, .lit 4⟩, ⟨0, 616, 8, .lit 1⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1897.envAt k g st.data) k st') (hnz : g 31 ≠ 0) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1904 (BaseB rt S σ0 m0 a c1904 (Q1904 bks i))
      (gOf (sigmaOf c1897 c1904 lf.S) (c1897.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c1904.rs = rsF ++ [(100, 88), (112, 88)] := rfl
  have hpos : c1904.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1904.rs.length - 7)).all c1904.born.contains = true := by decide
  have hbd : c1904.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, xs, bs, tq, L1, hL, hG, hx1, h8, h32⟩ := hq
  have hgot : got (g 31) 88 = [(g 31, 88)] := by unfold got; split <;> simp_all
  rw [hgot, List.singleton_append] at hL
  set g' := gOf (sigmaOf c1897 c1904 lf.S) (c1897.envAt k g st.data) with hg'
  have hgs := gsG'_keep hσ (by decide) (c1897.envAt k g st.data)
  have hG' := hG.keep hgs fun q hq => hk q (by rw [hL]; exact InBlk.cons hq _)
  have g100 : g' 100 = BitVec.ofNat 64 (xs.getD 0 0) := by rw [hg', hσ]; exact h32
  have g112 : g' 112 = g 31 := by rw [hg', hσ]; rfl
  have hb := hG.2.1
  have h0 : 0 < bs.length := by rw [hb.1, hx1]; decide
  obtain ⟨-, hin0, -, -, -⟩ := hb.2 0 h0
  rw [getD_lt 0 (hb.1 ▸ h0)] at hin0
  have hpr := hs'.2.2.1.1
  rw [hL, List.pairwise_cons] at hpr
  have hap : Apart (g 31) 88 (BitVec.ofNat 64 (xs.getD 0 0)) 88 := by
    rw [getD_lt 0 (hb.1 ▸ h0)]
    exact apart_inL (y := (g 31, 88)) hpr.1 hin0
  refine ⟨fun r b n h7 hb' => ?_, fun r r2 b n b2 n2 h7 h72 hne hb1 hb2 _ => ?_, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, Ln, ns, p, ks, 4, xs, bs, tq, L1, by rw [g112]; exact hL,
    ⟨hG', by rw [hg', hσ]; rfl, by rw [hx1, hg', hσ]; rfl⟩, by rw [g112]; exact h8, g100⟩
  · obtain ⟨e7, e8⟩ := region78 hrs g'
    rcases only78 rfl h7 hb' with rfl | rfl
    · rw [e7, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      obtain ⟨x, hx, hx1', hx2⟩ := hin0
      exact ⟨x, by rw [hL]; exact List.mem_cons_of_mem _ hx, by rw [g100, getD_lt 0 (hb.1 ▸ h0)]; exact hx1',
        by rw [g100, getD_lt 0 (hb.1 ▸ h0)]; exact hx2⟩
    · rw [e8, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      exact ⟨(g 31, 88), by rw [hL]; exact List.mem_cons_self, by rw [g112], by rw [g112]⟩
  · obtain ⟨e7, e8⟩ := region78 hrs g'
    rcases only78 rfl h7 hb1 with rfl | rfl <;> rcases only78 rfl h72 hb2 with rfl | rfl
    · exact absurd rfl hne
    · rw [e7, Option.some.injEq, Prod.mk.injEq] at hb1
      rw [e8, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb1
      obtain ⟨rfl, rfl⟩ := hb2
      rw [g100, g112]
      exact Apart.symm' hap
    · rw [e8, Option.some.injEq, Prod.mk.injEq] at hb1
      rw [e7, Option.some.injEq, Prod.mk.injEq] at hb2
      obtain ⟨rfl, rfl⟩ := hb1
      obtain ⟨rfl, rfl⟩ := hb2
      rw [g100, g112]
      exact hap
    · exact absurd rfl hne


/-- **`group[0]` without terms** (1904 to 1936): its fields loaded, the clone's terms the dangling `8`. -/
theorem e1904_1936 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1904 (BaseB rt S σ0 m0 a c1904 (Q1904 bks i)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1904 (.edge c1936 7 (some [(31, .load 7 48 8), (32, .load 7 16 8), (33, .lit 8),
      (60, .load 7 16 8), (61, .load 7 24 8), (62, .load 7 32 8), (63, .load 7 40 8), (1034, .load 7 56 8),
      (1035, .load 7 64 8), (1036, .load 7 72 8)]) (some [⟨0, 288, 8, .load 7 64 8⟩, ⟨0, 280, 8, .load 7 56 8⟩,
      ⟨0, 296, 8, .load 7 72 8⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1904.envAt k g st.data) k st')
    (hz : (c1904.envAt k g st.data).load 7 16 8 = 0) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1936 (BaseB rt S σ0 m0 a c1936 (Q1936 bks i))
      (gOf (sigmaOf c1904 c1936 lf.S) (c1904.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1904.rs = rsF ++ [(100, 88), (112, 88)] := rfl
  have hrs : c1936.rs = rsF ++ [(100, 88), (112, 88)] := rfl
  have hpos : c1936.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1936.rs.length - 7)).all c1936.born.contains = true := by decide
  have hbd : c1936.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, L1, hL, hG, h8, h100⟩ := hq
  set g' := gOf (sigmaOf c1904 c1936 lf.S) (c1904.envAt k g st.data) with hg'
  have hgs := gsG_keep hσ (by decide) (c1904.envAt k g st.data)
  have hG' := hG.keep hgs fun q hq => hk q (by rw [hL]; exact InBlk.cons hq _)
  obtain ⟨hlb, hin0, -, -⟩ := GS.first hG.1
  have hb7 : (c1904.envAt k g st.data).base 7 = BitVec.ofNat 64 (xs.getD 0 0) := by
    rw [Env.base_eq (region78 hrsA g).1, h100]
  rw [← hb7] at hlb
  obtain ⟨-, l16, l24, l32, l40, l48, l56, l64, l72⟩ := lb_loads (env := c1904.envAt k g st.data) hlb
  have hn0 : (bs.getD 0 default).terms.size = 0 := by
    rw [l16] at hz
    obtain ⟨⟨⟨c, -, -, hn, -⟩, -⟩, -⟩ := hlb
    exact ofNat_inj hn.1 (by decide) hz
  have g112 : g' 112 = g 112 := by rw [hg', hσ]; rfl
  have g100 : g' 100 = g 100 := by rw [hg', hσ]; rfl
  obtain ⟨hblk, hap⟩ := regs78 (g := g') (L1 := L1) (Lt := []) hrs (by rw [g112]; exact hL) hs'.2.2.1.1
    (by rw [g100, h100]; exact hin0)
  exact ⟨hblk, hap, (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, [], L1,
    by rw [g112]; exact hL, hG', by rw [g112]; exact h8, by rw [g100]; exact h100,
    .inl ⟨hn0, rfl, by rw [hg', hσ]; rfl⟩, by rw [hg', hσ]; exact l48, by rw [hg', hσ]; exact l16,
    by rw [hg', hσ]; exact l16, by rw [hg', hσ]; exact l24, by rw [hg', hσ]; exact l32, by rw [hg', hσ]; exact l40,
    by rw [hg', hσ]; exact l56, by rw [hg', hσ]; exact l64, by rw [hg', hσ]; exact l72⟩

/-- **`group[0]` with terms** (1904 to 1923): its fields stashed, `__rust_alloc(48 n, 8)` for their copy. -/
theorem e1904_1923 (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1904 (BaseB rt S σ0 m0 a c1904 (Q1904 bks i)) g st (rtRel σ0.own))
    {lf : Leaf} (hok : leafOk c1904 (.edge c1923 7 (some [(112, .ptr 8 0), (31, .lit 8), (32, nbytes (.load 7 16 8)),
      (33, .load 7 8 8), (34, nbytes (.load 7 16 8)), (35, .load 7 16 8), (100, .ptr 7 0), (1002, .load 7 48 8),
        (1008, .load 7 16 8),
      (1009, .load 7 24 8), (1010, .load 7 32 8), (1011, .load 7 40 8), (1034, .load 7 56 8), (1035, .load 7 64 8),
      (1036, .load 7 72 8)])
      (some [⟨0, 24, 8, .load 7 48 8⟩, ⟨0, 96, 8, .load 7 40 8⟩, ⟨0, 88, 8, .load 7 32 8⟩, ⟨0, 80, 8, .load 7 24 8⟩,
        ⟨0, 72, 8, .load 7 16 8⟩, ⟨0, 288, 8, .load 7 64 8⟩, ⟨0, 280, 8, .load 7 56 8⟩, ⟨0, 296, 8, .load 7 72 8⟩]))
      lf = true)
    {st' : MachineState} (hl : lf.Holds (c1904.envAt k g st.data) k st')
    (hnz : (c1904.envAt k g st.data).load 7 16 8 ≠ 0) :
    At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1923 (BaseB rt S σ0 m0 a c1923 (Q1923 bks i))
      (gOf (sigmaOf c1904 c1923 lf.S) (c1904.envAt k g st.data)) st' (rtRel σ0.own) := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1904.rs = rsF ++ [(100, 88), (112, 88)] := rfl
  have hrs : c1923.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1923.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1923.rs.length - 7)).all c1923.born.contains = true := by decide
  have hbd : c1923.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, Ln, ns, p, ks, cap, xs, bs, tq, L1, hL, hG, h8, h100⟩ := hq
  set g' := gOf (sigmaOf c1904 c1923 lf.S) (c1904.envAt k g st.data) with hg'
  have hgs := gsG_keep hσ (by decide) (c1904.envAt k g st.data)
  have hG' := hG.keep hgs fun q hq => hk q (by rw [hL]; exact InBlk.cons hq _)
  obtain ⟨hlb, -, -, htw⟩ := GS.first hG.1
  have hb7 : (c1904.envAt k g st.data).base 7 = BitVec.ofNat 64 (xs.getD 0 0) := by
    rw [Env.base_eq (region78 hrsA g).1, h100]
  rw [← hb7] at hlb
  obtain ⟨l8, l16, l24, l32, l40, l48, l56, l64, l72⟩ := lb_loads (env := c1904.envAt k g st.data) hlb
  have hn0 : 0 < (bs.getD 0 default).terms.size := by
    rw [l16] at hnz
    exact Nat.pos_of_ne_zero fun h0 => hnz (by rw [h0]; rfl)
  have h48 : 48 * (bs.getD 0 default).terms.size < 2 ^ 64 := by unfold NoWrap at htw; omega
  have g112 : g' 112 = g 112 := by
    rw [hg', hσ]
    show (c1904.envAt k g st.data).base 8 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (region78 hrsA g).2]
    exact BitVec.add_zero _
  have g100 : g' 100 = g 100 := by
    rw [hg', hσ]
    show (c1904.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _
    rw [Env.base_eq (region78 hrsA g).1]
    exact BitVec.add_zero _
  exact ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, Ln, ns, p, ks, cap, xs, bs, tq, L1,
    by rw [g112]; exact hL, hG', by rw [g112]; exact h8, by rw [g100]; exact h100, hn0, by rw [hg', hσ]; rfl,
    by rw [hg', hσ]; exact nbytes_eval l16 h48, by rw [hg', hσ]; exact l8, by rw [hg', hσ]; exact nbytes_eval l16 h48,
    by rw [hg', hσ]; exact l16, by rw [hg', hσ]; exact l48, by rw [hg', hσ]; exact l16, by rw [hg', hσ]; exact l24,
    by rw [hg', hσ]; exact l32, by rw [hg', hσ]; exact l40, by rw [hg', hσ]; exact l56, by rw [hg', hσ]; exact l64,
    by rw [hg', hσ]; exact l72⟩

/-! ## The walks -/

/-- **The group sorted** (`c1884`): `filled`'s `malloc(88)` next. -/
theorem step_c1884 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1884
      (BaseB rt S σ0 m0 a c1884 (Q1884 bks i)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1886
        (BaseB rt S σ0 m0 a c1886 (Q1886 bks i)) g st (rtRel σ0.own)) st := by
  have hw := w1884_ok
  rw [w1884] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1884 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e1884_1886 h hS hA h1 hl⟩, trivial⟩

/-- **`filled`'s `malloc(88)`** (`c1886`). -/
theorem step_c1886 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1886
      (BaseB rt S σ0 m0 a c1886 (Q1886 bks i)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1887
        (BaseB rt S σ0 m0 a c1887 (Q1887 bks i)) g st (rtRel σ0.own)) st := by
  have hw := w1886_ok
  rw [w1886] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1886 ⟨rfl, trivial⟩
    ⟨fun st' hl => e1886_1887 h hSr hmal hA h1 hl rfl, trivial⟩

/-- **`filled`'s buffer** (`c1887`): null a stop, else `group[0]`'s slot. -/
theorem step_c1887 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1887
      (BaseB rt S σ0 m0 a c1887 (Q1887 bks i)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1891
        (BaseB rt S σ0 m0 a c1891 (Q1891 bks i)) g st (rtRel σ0.own)) st := by
  have hw := w1887_ok
  rw [w1887] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  have h1' := h1
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h1'
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1887 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => (stop_leaf hp hA (by rfl) hl.1 h1'.2 (by decide) hl.2.2).mono fun _ h => .inl h,
     fun st' hl => .done _ (.inr ⟨_, e1887_1891 h hS hA h2 hl (c_and_ne (c_eq_f hl.2.1.1))⟩), trivial⟩

/-- **`group[0]`'s slot** (`c1891`): `group[0]` read. -/
theorem step_c1891 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1891
      (BaseB rt S σ0 m0 a c1891 (Q1891 bks i)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1904
        (BaseB rt S σ0 m0 a c1904 (Q1904 bks i)) g st (rtRel σ0.own)) st := by
  have hw := w1891_ok
  rw [w1891] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1891 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e1891_1904 h hS hA h1 hl⟩, trivial⟩

/-- **`filled`'s `malloc(88)` with one block** (`c1896`). -/
theorem step_c1896 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hSr : Sr + fsz ≤ S) (hmal : MallocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1896
      (BaseB rt S σ0 m0 a c1896 (Q1896 bks i)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1897
        (BaseB rt S σ0 m0 a c1897 (Q1897 bks i)) g st (rtRel σ0.own)) st := by
  have hw := w1896_ok
  rw [w1896] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1896 ⟨rfl, trivial⟩
    ⟨fun st' hl => e1896_1897 h hSr hmal hA h1 hl rfl, trivial⟩

/-- **`filled`'s buffer with one block** (`c1897`): null a stop, else `group[0]` block `j`. -/
theorem step_c1897 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1897
      (BaseB rt S σ0 m0 a c1897 (Q1897 bks i)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1904
        (BaseB rt S σ0 m0 a c1904 (Q1904 bks i)) g st (rtRel σ0.own)) st := by
  have hw := w1897_ok
  rw [w1897] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  have h1' := h1
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h1'
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1897 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => (stop_leaf hp hA (by rfl) hl.1 h1'.2 (by decide) hl.2.2).mono fun _ h => .inl h,
     fun st' hl => .done _ (.inr ⟨_, e1897_1904 h hS hA h2 hl (c_and_ne (c_eq_f hl.2.1.1))⟩), trivial⟩

/-- **`group[0]`** (`c1904`): without terms its clone ready (1936), with them their copy's `__rust_alloc` (1923). -/
theorem step_c1904 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalanceInputs rt S σ0 a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1904
      (BaseB rt S σ0 m0 a c1904 (Q1904 bks i)) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1936 (BaseB rt S σ0 m0 a c1936 (Q1936 bks i)) g st (rtRel σ0.own) ∨
      At2 k m0 fsz (Quiet σ0 S a m0) (Hp σ0 m0) c1923
        (BaseB rt S σ0 m0 a c1923 (Q1923 bks i)) g st (rtRel σ0.own)) st := by
  have hw := w1904_ok
  rw [w1904] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1904 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e1904_1936 h hS hA h1 hl (c_and_eq (c_eq_t hl.2.1.1)))⟩,
     fun st' hl => .done _ ⟨_, .inr (e1904_1923 h hS hA h2 hl (c_and_ne (c_eq_f hl.2.1.1)))⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
