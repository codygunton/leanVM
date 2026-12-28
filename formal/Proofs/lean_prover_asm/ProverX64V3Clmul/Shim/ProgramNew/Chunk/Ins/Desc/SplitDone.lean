module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Desc.SplitTrans

/-!
# A full leaf's split: the nodes after it

The leaf `n` split for a key at `i` (`kv g`, its word `78`, an empty `Vec`): the left half `nL'`
(the leaf's address) and the right half `nR'` (the new node, detached), the key in one of them.
`split_done`: the nodes `ns'` (`n` replaced by `nL'`, `nR'` added) are the blocks loop's facts with
the middle entry's `Vec` out of them (`PBase`), linked but for `nR'` (`LinksX`), of the same
entries.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr

set_option Elab.async false

@[expose] public section

/-- The key's entry: the word, an empty `Vec<u16>` (capacity `0`, the dangling buffer `2`). -/
def kv (g : Nat → BitVec 64) : Nat × Nat × Nat × Nat := ((g 78).toNat, 0, 2, 0)

/-- The left half after the split. -/
def nL' (i : Nat) (n : FNode) (g : Nat → BitVec 64) : FNode :=
  if sgt i then n.lHalf (smid i) else (n.lHalf (smid i)).insV (sidx i) (kv g)

/-- The right half after the split. -/
def nR' (i : Nat) (n : FNode) (g : Nat → BitVec 64) : FNode :=
  if sgt i then (n.rHalf (smid i) (g 81)).insV (sidx i) (kv g) else n.rHalf (smid i) (g 81)

/-- The key's half after the split. -/
def nT' (i : Nat) (n : FNode) (g : Nat → BitVec 64) : FNode :=
  (xHalf i n (g 81)).insV (sidx i) (kv g)

/-- The nodes after the split. -/
def sNs (i : Nat) (ns : List FNode) (n : FNode) (g : Nat → BitVec 64) : List FNode :=
  setN ns (nL' i n g) ++ [nR' i n g]

theorem halves'_at {i : Nat} {n : FNode} {g : Nat → BitVec 64} {d : DataMem}
    (hx : (nT' i n g).At d) (ho : (oHalf i n (g 81)).At d) :
    (nL' i n g).At d ∧ (nR' i n g).At d := by
  unfold nT' xHalf at hx
  unfold oHalf at ho
  unfold nL' nR'
  cases hs : sgt i <;> simp only [hs, Bool.false_eq_true, ↓reduceIte] at hx ho ⊢
  · exact ⟨hx, ho⟩
  · exact ⟨ho, hx⟩

theorem nT'_mem {i : Nat} {n : FNode} {g : Nat → BitVec 64} :
    nT' i n g = nL' i n g ∨ nT' i n g = nR' i n g := by
  unfold nT' xHalf nL' nR'
  cases sgt i
  · exact .inl rfl
  · exact .inr rfl

/-- **Links with one detached node added**: a node of `parent` `0`, no edges, a new address. -/
theorem linksX_add {ns : List FNode} {root : BitVec 64} {H : Nat} (hl : Links ns root H)
    {x : FNode} (hxa : ∀ m ∈ ns, m.a ≠ x.a) (hx0 : x.a ≠ 0) (hxp : x.p = 0) (hxe : x.edges = []) :
    LinksX (ns ++ [x]) root H x.a := by
  have mem : ∀ m ∈ ns ++ [x], m ∈ ns ∨ m = x := fun m hm => by
    simpa using List.mem_append.mp hm
  refine ⟨?_, ?_, fun m hm => ?_, fun m hm hp => ?_, fun m hm hp => ?_, fun m hm j hj => ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨hl.nodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
    rw [hb]
    exact hxa m hm
  · obtain ⟨r, hr, h1, h2, h3⟩ := hl.hroot
    exact ⟨r, List.mem_append_left _ hr, h1, h2, h3⟩
  · rcases mem m hm with hm | rfl
    · exact hl.ne0 m hm
    · exact hx0
  · rcases mem m hm with hm | rfl
    · exact .inl (hl.top m hm hp)
    · exact .inr rfl
  · rcases mem m hm with hm | rfl
    · obtain ⟨p, hp, h1, h2, h3⟩ := hl.up m hm hp
      exact ⟨p, List.mem_append_left _ hp, h1, h2, h3⟩
    · exact absurd hxp hp
  · rcases mem m hm with hm | rfl
    · obtain ⟨c, hc, h1, h2, h3, h4⟩ := hl.down m hm j hj
      exact ⟨c, List.mem_append_left _ hc, h1, h2, h3, h4⟩
    · rw [hxe] at hj
      cases hj

/-- **A node's height is at most the root's.** -/
theorem h_le_root {ns : List FNode} {root : BitVec 64} {H : Nat} (hl : Links ns root H)
    {m : FNode} (hm : m ∈ ns) : m.h ≤ H := by
  obtain ⟨r, hr, hra, hrh, -⟩ := hl.hroot
  have := mem_pre_root hl m hm
  rw [← hra] at this
  exact (pre_anc hl H r hr hrh m this).1

theorem mem_insertIdx' {l : List (Nat × Nat × Nat × Nat)} {i : Nat} (hi : i ≤ l.length)
    {a b : Nat × Nat × Nat × Nat} (h : a ∈ l.insertIdx i b) : a = b ∨ a ∈ l :=
  (List.mem_insertIdx hi).mp h

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- Two distinct blocks the function holds are at distinct addresses. -/
theorem blk_addr_ne {cj : Nat} {ex : List HeapBlock} {g : Nat → BitVec 64} {d : MachineData}
    (hb : BlkG rt r cj ex g d) {x y : HeapBlock} (hx : x ∈ ex) (hy : y ∈ ex) (hne : x ≠ y) :
    x.1 ≠ y.1 := by
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, σ, hrtσ, -, -, -, ⟨-, how⟩, -, -⟩ := hrt
  have mx := List.mem_cons_of_mem (g 31, 128 * r.prog.length) (List.mem_append_right
    (bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj) hx)
  have my := List.mem_cons_of_mem (g 31, 128 * r.prog.length) (List.mem_append_right
    (bytecodeBlocks d.dmem (nBlk r.prog.length) (g 65).toNat cj) hy)
  have hap := ProverAsm.Bus.X64.BTree.apart_of_mem hrtσ.2.1.1.2.1 (how _ mx).2.1 (how _ my).2.1 hne
  have px := (how _ mx).1
  have py := (how _ my).1
  intro he
  unfold Apart at hap
  rw [he] at hap
  omega

end

/-- The insert's entry adds no block. -/
theorem blocks_insV (x : FNode) (s : Nat) (g : Nat → BitVec 64) :
    (x.insV s (kv g)).blocks = x.blocks := by
  simp only [FNode.blocks, FNode.insV, FNode.size]
  rw [vblocks_insertIdx (v := kv g) rfl]
  rfl

theorem nLR_blocks (i : Nat) (n : FNode) (g : Nat → BitVec 64) :
    (nL' i n g).blocks ++ (nR' i n g).blocks =
      (n.lHalf (smid i)).blocks ++ (n.rHalf (smid i) (g 81)).blocks := by
  unfold nL' nR'
  cases sgt i <;> simp [blocks_insV]

theorem nLR_len {i : Nat} (hi : i ≤ 11) {n : FNode} (h11 : n.vals.length = 11) (g : Nat → BitVec 64) :
    (nL' i n g).vals.length + (nR' i n g).vals.length = 11 := by
  obtain ⟨h4, h6, hsl, hx6, hxl, -, -⟩ := split_nums hi
  have hsl' : sidx i ≤ (if sgt i then 10 - smid i else smid i) := hxl ▸ hsl
  unfold nL' nR'
  cases hs : sgt i <;>
    simp only [hs, Bool.false_eq_true, ↓reduceIte, FNode.insV, FNode.lHalf, FNode.rHalf] at hsl' ⊢
  · rw [List.length_insertIdx_of_le_length (by simp only [List.length_take, h11]; omega)]
    simp only [List.length_take, List.length_drop, h11]
    omega
  · rw [List.length_insertIdx_of_le_length (by simp only [List.length_drop, h11]; omega)]
    simp only [List.length_take, List.length_drop, h11]
    omega

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **The nodes after the split**. -/
theorem split_done {cj w i : Nat} (hi : i ≤ 11) {ns : List FNode} {n : FNode} {g : Nat → BitVec 64}
    {d : MachineData} (hctx : SCtx rt r cj w ns n g d) (hmid : MidG n (smid i) g)
    (hL : (nL' i n g).At d.dmem) (hR : (nR' i n g).At d.dmem) :
    PBase rt r cj w (sNs i ns n g) (vecBlock 2 (g 97).toNat (g 98).toNat) g d ∧
      LinksX (sNs i ns n g) (g 69) (g 70).toNat (g 81) ∧ entries (sNs i ns n g) = (g 71).toNat ∧
      (∀ m ∈ sNs i ns n g, m.At d.dmem) ∧ nL' i n g ∈ sNs i ns n g ∧ nR' i n g ∈ sNs i ns n g ∧
      g 81 ≠ g 69 ∧ (g 99).toNat ≤ (g 97).toNat ∧ (g 97).toNat < 2 ^ 63 ∧
      (g 99).toNat ≤ w - 1 - loW cj ∧ (g 97).toNat ≤ 2 ^ 15 := by
  obtain ⟨⟨hb, hcj, h67, h72, hlo, hhi, h74, h71, hvo⟩, hl, he, hat, hn, hna, hh0, h11, h81⟩ := hctx
  obtain ⟨h4, h6, hsl, hx6, hxl, -, -⟩ := split_nums hi
  have hsl' : sidx i ≤ (if sgt i then 10 - smid i else smid i) := hxl ▸ hsl
  obtain ⟨hv, hle⟩ := hmid
  have hm : smid i < n.vals.length := by omega
  have hvm : n.vals[smid i] = ((g 96).toNat, (g 97).toNat, (g 98).toNat, (g 99).toNat) :=
    (List.getElem?_eq_some_iff.mp hv).2
  have hLa : (nL' i n g).a = n.a := by unfold nL'; cases sgt i <;> rfl
  have hRa : (nR' i n g).a = g 81 := by unfold nR'; cases sgt i <;> rfl
  have hsame : SameLinks n (nL' i n g) := by
    unfold nL'
    cases sgt i
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  -- the new node's address is none of the nodes'
  have hnd := (List.nodup_append.mp (RtIn.nodup hb.2.2.2.2.2.2.2.2.2.2.2)).2.1
  have hR81 : (g 81, 368) ∈ flatBlocks ns ++ [(g 81, 368)] := by simp
  have hfresh : ∀ m ∈ ns, m.a ≠ g 81 := by
    intro m hm' he'
    have hmF : (m.a, m.size) ∈ flatBlocks ns ++ [(g 81, 368)] :=
      List.mem_append_left _ (node_mem_flat hm')
    by_cases hsz : m.size = 368
    · exact (List.nodup_append.mp hnd).2.2 _ (node_mem_flat hm') _ (List.mem_singleton_self _)
        (by rw [he', hsz])
    · exact blk_addr_ne hb hmF hR81 (fun h => hsz (congrArg Prod.snd h)) he'
  have hlS := links_setN hl hn hsame
  have hLX : LinksX (sNs i ns n g) (g 69) (g 70).toNat (g 81) := by
    have := linksX_add hlS (x := nR' i n g) (fun m hm' => by
      rw [hRa]
      rcases mem_setN hm' with rfl | ⟨hm', -⟩
      · rw [hLa]; exact hfresh n hn
      · exact hfresh m hm') (by rw [hRa]; exact h81)
      (by unfold nR'; cases sgt i <;> rfl) (by unfold nR'; cases sgt i <;> rfl)
    rwa [hRa] at this
  -- the blocks
  obtain ⟨rest, hp1, hp2, -⟩ := flatBlocks_setN_perm (n' := nL' i n g) hl.nodup hn hLa
  have hhb := halves_blocks n hh0 hm (g 81)
  rw [hvm] at hhb
  have hperm : (flatBlocks ns ++ [(g 81, 368)]).Perm
      (flatBlocks (sNs i ns n g) ++ vecBlock 2 (g 97).toNat (g 98).toNat) := by
    rw [List.perm_iff_count]
    intro x
    have c1 := List.perm_iff_count.mp hp1 x
    have c2 := List.perm_iff_count.mp hp2 x
    have c3 := List.perm_iff_count.mp hhb x
    have c4 := congrArg (List.count x) (nLR_blocks i n g)
    simp only [sNs, flatBlocks, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.count_append] at c1 c2 c3 c4 ⊢
    omega
  have hfromN : ∀ v ∈ n.vals, v.2.2.2 ≤ w - 1 - loW cj ∧ v.2.1 ≤ 2 ^ 15 := hvo n hn
  have hmv := hfromN _ (List.mem_of_getElem? hv)
  refine ⟨⟨BlkG.perm hb hperm, hcj, h67, h72, hlo, hhi, h74, h71, ?_⟩, hLX, ?_, ?_, ?_, ?_, ?_,
    hle, Nat.lt_of_le_of_lt hmv.2 (by decide), hmv.1, hmv.2⟩
  · -- the `Vec`s' lengths
    intro m hm' v hv'
    have hkv : (kv g).2.2.2 ≤ w - 1 - loW cj ∧ (kv g).2.1 ≤ 2 ^ 15 := ⟨Nat.zero_le _, Nat.zero_le _⟩
    rcases List.mem_append.mp hm' with hm' | hm'
    · rcases mem_setN hm' with rfl | ⟨hm', -⟩
      · unfold nL' at hv'
        cases hs : sgt i <;>
          simp only [hs, Bool.false_eq_true, ↓reduceIte, FNode.insV, FNode.lHalf] at hv' hsl'
        · rcases mem_insertIdx' (by simp only [List.length_take, h11]; omega) hv' with rfl | hv'
          · exact hkv
          · exact hfromN v (List.mem_of_mem_take hv')
        · exact hfromN v (List.mem_of_mem_take hv')
      · exact hvo m hm' v hv'
    · rw [List.mem_singleton] at hm'
      subst hm'
      unfold nR' at hv'
      cases hs : sgt i <;>
        simp only [hs, Bool.false_eq_true, ↓reduceIte, FNode.insV, FNode.rHalf] at hv' hsl'
      · exact hfromN v (List.mem_of_mem_drop hv')
      · rcases mem_insertIdx' (by simp only [List.length_drop, h11]; omega) hv' with rfl | hv'
        · exact hkv
        · exact hfromN v (List.mem_of_mem_drop hv')
  · have := entries_setN hl.nodup hn hLa
    have hlen := nLR_len hi h11 g
    rw [he, h11] at this
    have e : entries (sNs i ns n g) = entries (setN ns (nL' i n g)) + (nR' i n g).vals.length := by
      simp only [sNs, entries, List.map_append, List.map_cons, List.map_nil, List.sum_append,
        List.sum_cons, List.sum_nil, Nat.add_zero]
    rw [e]
    omega
  · intro m hm'
    rcases List.mem_append.mp hm' with hm' | hm'
    · rcases mem_setN hm' with rfl | ⟨hm', hma⟩
      · exact hL
      · exact hat m hm' (by rw [← hLa]; exact hma)
    · rw [List.mem_singleton] at hm'
      subst hm'
      exact hR
  · exact List.mem_append_left _ (setN_mem hn hLa)
  · exact List.mem_append_right _ (List.mem_singleton_self _)
  · obtain ⟨rt', hr', hra, -, -⟩ := hl.hroot
    rw [← hra]
    exact fun h => hfresh rt' hr' h.symm

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
