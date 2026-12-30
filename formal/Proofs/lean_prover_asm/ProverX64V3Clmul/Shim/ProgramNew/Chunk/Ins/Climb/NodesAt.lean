module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.Split
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.InsMem

/-!
# The nodes in memory across an insert and a split

- `insCfg_at`: after the insert into `P` at `i` of the node `R`, every node is in memory given `P`'s
  new node (`FNode.ins`), `R`'s and each moved child's new `parent` and `parent_idx`, and the other
  nodes' bytes kept.
- `splitCfg_at`: after `P`'s split at `m` into `N`, the same for the halves and `N`'s children.
- `flatBlocks_splitCfg`: the split's blocks, its middle entry's `Vec` out of the nodes, `N` in.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins

open NativeRustcX64 ProverAsm.Model.End
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

section
variable {ns : List FNode} {root : BitVec 64} {H : Nat} {D : BitVec 64 → Prop} {P R : FNode}
  {d0 d : DataMem}

/-- **The nodes after an insert, in memory**. -/
theorem insCfg_at (hl : LinksD ns root H D) (hP : P ∈ ns) (hR : R ∈ ns)
    (hat : ∀ m ∈ ns, m.At d0) {i : Nat} {e : Nat × Nat × Nat × Nat}
    (hother : ∀ m ∈ ns, m.a ≠ P.a → m.a ≠ R.a → ¬(m.p = P.a ∧ i + 1 ≤ m.pi) →
      AgreeBlks [(m.a, m.size)] d0 d)
    (hPd : (P.ins i e R.a).At d) (hRd : ({ R with p := P.a, pi := i + 1 } : FNode).At d)
    (hch : ∀ m ∈ ns, m.a ≠ P.a → m.a ≠ R.a → m.p = P.a → i + 1 ≤ m.pi →
      ({ m with pi := m.pi + 1 } : FNode).At d) :
    ∀ m ∈ insCfg ns P i e R.a, m.At d := by
  intro m hm
  obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
  by_cases h1 : m.a = P.a
  · rw [hl.eq_of_a hm' hP h1, insUpd_P]; exact hPd
  by_cases h2 : m.a = R.a
  · obtain rfl := hl.eq_of_a hm' hR h2
    rw [insUpd_R (fun h => h1 h)]
    exact hRd
  · rw [insUpd_other h1 h2]
    split
    · rename_i hc
      exact hch m hm' h1 h2 hc.1 hc.2
    · rename_i hc
      exact (hat m hm').congr (hother m hm' h1 h2 hc)

/-- **The nodes after a split, in memory**. -/
theorem splitCfg_at (hl : LinksD ns root H D) (hP : P ∈ ns) (hat : ∀ m ∈ ns, m.At d0) {m : Nat}
    {N : BitVec 64}
    (hother : ∀ c ∈ ns, c.a ≠ P.a → ¬(c.p = P.a ∧ m + 1 ≤ c.pi) → AgreeBlks [(c.a, c.size)] d0 d)
    (hLd : (splitL P m).At d) (hNd : (splitR P m N).At d)
    (hch : ∀ c ∈ ns, c.a ≠ P.a → c.p = P.a → m + 1 ≤ c.pi →
      ({ c with p := N, pi := c.pi - (m + 1) } : FNode).At d) :
    ∀ c ∈ splitCfg ns P m N, c.At d := by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | hc
  · exact hNd
  obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
  by_cases h1 : c.a = P.a
  · rw [hl.eq_of_a hc' hP h1, splitUpd_P]; exact hLd
  · rw [splitUpd_other h1]
    split
    · rename_i h2
      exact hch c hc' h1 h2.1 h2.2
    · rename_i h2
      exact (hat c hc').congr (hother c hc' h1 h2)

/-- **The split's blocks**: the middle entry's `Vec` leaves the nodes, `N`'s block joins them. -/
theorem flatBlocks_splitCfg (hl : LinksD ns root H D) (hP : P ∈ ns) (hh : 0 < P.h) {m : Nat}
    (hm : m < P.vals.length) {N : BitVec 64} :
    (vecBlock 2 P.vals[m].2.1 P.vals[m].2.2.1 ++ flatBlocks (splitCfg ns P m N)).Perm
      ((N, 464) :: flatBlocks ns) := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hP
  have hnd := hl.nodup
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons, List.mem_map,
    List.mem_cons] at hnd
  have hb : ∀ c, c.a ≠ P.a → (splitUpd P m N c).blocks = c.blocks := fun c hc => by
    rw [splitUpd_other hc]; split <;> rfl
  have h1 : l1.flatMap (fun c ↦ (splitUpd P m N c).blocks) = l1.flatMap FNode.blocks :=
    List.flatMap_congr fun c hc => hb c fun he => hnd.2.2 c.a ⟨c, hc, rfl⟩ P.a (.inl rfl) he
  have h2 : l2.flatMap (fun c ↦ (splitUpd P m N c).blocks) = l2.flatMap FNode.blocks :=
    List.flatMap_congr fun c hc => hb c fun he => hnd.2.1.1 ⟨c, hc, he⟩
  have hne : P.h ≠ 0 := Nat.pos_iff_ne_zero.mp hh
  -- `P`'s entries: those before `m`, the middle, those after
  have hv : P.vals = P.vals.take m ++ P.vals[m] :: P.vals.drop (m + 1) := by
    rw [← List.drop_eq_getElem_cons hm, List.take_append_drop]
  have hPv : FNode.vblocks P.vals = FNode.vblocks (P.vals.take m) ++
      (vecBlock 2 P.vals[m].2.1 P.vals[m].2.2.1 ++ FNode.vblocks (P.vals.drop (m + 1))) := by
    conv_lhs => rw [hv]
    simp only [FNode.vblocks, List.flatMap_append, List.flatMap_cons]
  unfold flatBlocks splitCfg
  simp only [List.flatMap_cons, List.flatMap_append, List.map_append, List.map_cons,
    List.flatMap_map, splitUpd_P]
  rw [h1, h2, List.perm_iff_count]
  intro b
  simp only [FNode.blocks, splitL, splitR, FNode.size, hne, ↓reduceIte, hPv, List.count_append,
    List.count_cons]
  omega

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins
