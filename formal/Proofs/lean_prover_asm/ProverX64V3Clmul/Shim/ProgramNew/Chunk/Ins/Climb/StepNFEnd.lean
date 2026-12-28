module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepNF

/-!
# A level of the climb: a non-full parent's last walk

`kl_pg`: from `KL` (the parent ready for the middle entry's key and the right half), the walk writes
them and reparents the right half and the children that move up, to the key's entry `PG`: the nodes
of `insCfg` linked from the root, in memory, one entry more.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.End hiding arrayBlocks bucketBlocks bytecodeBlocks hintsBlocks rhintBlocks
open ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew.Coll (AgreeBlks)

set_option Elab.async false

@[expose] public section

section
variable {ns : List FNode} {root : BitVec 64} {H : Nat} {D : BitVec 64 → Prop} {P Rn : FNode}
  {i : Nat} {e : Nat × Nat × Nat × Nat}

/-- A node other than `P` keeps its entries. -/
theorem insUpd_vals {R : BitVec 64} {m : FNode} (h : m.a ≠ P.a) :
    (insUpd P i e R m).vals = m.vals := by
  unfold insUpd; simp only [h, ↓reduceIte]; split
  · rfl
  · split <;> rfl

/-- **The insert keeps the entries' `Vec`s' bounds**, the new entry within them. -/
theorem vecsOk_insCfg {R : BitVec 64} {L : Nat} (hl : LinksD ns root H D) (hP : P ∈ ns)
    (hv : VecsOk ns L) (hi : i ≤ P.vals.length) (he : e.2.2.2 ≤ L ∧ e.2.1 ≤ 2 ^ 15) :
    VecsOk (insCfg ns P i e R) L := by
  intro m hm x hx
  obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
  by_cases h : m.a = P.a
  · obtain rfl := hl.eq_of_a hm' hP h
    unfold insUpd at hx
    simp only [↓reduceIte, FNode.ins] at hx
    rcases (List.mem_insertIdx hi).mp hx with rfl | hx
    · exact he
    · exact hv m hm' x hx
  · rw [insUpd_vals h] at hx
    exact hv m hm' x hx

/-- **The right half no longer detached**: after the insert, a node of `parent` `0` is the root. -/
theorem insCfg_toLinks (hl : LinksD ns root H (· = Rn.a)) (hP : P ∈ ns) (hR : Rn ∈ ns)
    (hRP : Rn.a ≠ P.a) (hl' : LinksD (insCfg ns P i e Rn.a) root H (· = Rn.a)) :
    Links (insCfg ns P i e Rn.a) root H :=
  hl'.toLinks fun n hn hp hD => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    rw [insUpd_a] at hD
    obtain rfl := hl.eq_of_a hm hR hD
    rw [insUpd_R hRP] at hp
    exact absurd hp (hl.ne0 P hP)

end

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **`KL` to the key's entry.** -/
theorem kl_pg (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w pi n : Nat} (hn : n < 11) (hpin : pi ≤ n)
    (hok : okNF pi n = true) {c91 c92 c95 : BitVec 64} {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S (KL pi n) (QI rt r cj w (vecBlock 2 c91.toNat c92.toNat) 0 (· = c95) 89 n
      pi (insF pi n) (ENF c91 c92 c95)) g st) :
    Eventually (step1 Host.exe) (r.In S PG (PPG rt r cj w)) st := by
  simp only [okNF, Bool.and_eq_true] at hok
  obtain ⟨l, hw, hP⟩ := m1_spec hok.2
  simp only [Bool.and_eq_true] at hP
  have hal := atLeaf_sound hP.1
  refine walk_one hr.1 hA hw (.inl rfl) (by rw [hal.stop]; trivial) fun st' ⟨hm, _, hpc⟩ => ?_
  rw [hal.stop] at hpc
  obtain ⟨ns, nR, nT, v, d0, X, hQ⟩ := hA.p
  obtain ⟨hcx, hX, hXa, hXL, hiL, hL, hXh, hRh, -, -, hE⟩ := id hQ
  obtain ⟨hnodes, hbk, hcls⟩ :=
    ins_final hr hS (take_rs rfl) hA hQ (rX := 11) (rR := 12) (r0 := 13) rfl rfl
      (fun j hj => kl_ch hj) rfl (okI_all n hn pi (by omega)) hm (writesWithin_of_edgeOk2 hal.ok)
      hP.2
  obtain ⟨-, e91, e92, e95⟩ := hE
  rw [gQ_lt (by decide)] at e91 e92 e95
  subst e91 e92 e95
  let env := (KL pi n).envAt r.k g st.data
  have hl := hcx.links
  have hR := hcx.hR
  have hX0 : X.a ≠ 0 := hl.ne0 X hX
  have hRX : nR.a ≠ X.a := fun he => by rw [hl.eq_of_a hR hX he] at hRh; omega
  have hel : X.edges.length = n + 1 := by
    rw [((hcx.at0 X hX).2.2.2.2.2.2 hXh).1, hXL]
  set e : Nat × Nat × Nat × Nat := eOf g
  set ns' := insCfg ns X pi e nR.a with hns'
  have hlD : LinksD ns' (g 69) (g 70).toNat (· = nR.a) :=
    insCfg_links (hl.mono fun a h => h.trans hcx.hRa.symm) hX hR hcx.hRp hRh
      (fun h => hcx.hR69 (hcx.hRa.symm.trans h)) (by omega)
  have hlinks : Links ns' (g 69) (g 70).toNat :=
    insCfg_toLinks (hl.mono fun a h => h.trans hcx.hRa.symm) hX hR hRX hlD
  -- the key's entry's node: a leaf, not `X`
  have hTX : nT.a ≠ X.a := fun he => by
    rw [hl.eq_of_a hcx.hT hX he] at hcx; exact absurd hcx.hTh (by omega)
  -- the ghosts at `PG`
  let g' := gOf σPG env
  have hg : ∀ j, j ≠ 71 → j ≠ 85 → g' j = g j := fun j h1 h2 => by
    refine Coll.gOf_none ?_
    simp only [σPG, List.lookup_cons, List.lookup_nil]
    rw [show (j == 71) = false from by simpa using h1, show (j == 85) = false from by simpa using h2]
  have hb := hcx.base
  obtain ⟨-, hcj, h67, h72, hlo, hhi, h74, h71, hvo⟩ := hb
  have hw14 : w - loW cj ≤ 2 ^ 14 := by simp only [hiW, loW] at hhi ⊢; omega
  have e71 : g' 71 = g 71 + 1#64 := by
    show BinOp.apply .add .W64 (g 71) (BitVec.ofNat 64 1) = _
    rw [Chunk.add64]
  have h71' : (g' 71).toNat = (g 71).toNat + 1 := by
    rw [e71, toNat_add_one (by omega)]
  have e85 : g' 85 = g 80 + BitVec.ofNat 64 (96 + 24 * (g 79).toNat) := by
    show BinOp.apply .add .W64 (BinOp.apply .add .W64 (g 80) (BinOp.apply .mul .W64
      (BinOp.apply .add .W64 (g 79) (BinOp.apply .mul .W64 (g 79) (BitVec.ofNat 64 2)))
      (BitVec.ofNat 64 8))) (BitVec.ofNat 64 96) = _
    rw [Chunk.add64, Chunk.add64, Chunk.mul64, Chunk.add64, Chunk.mul64]
    exact ent_addr _ _
  have hbk' : BlkG rt r cj (flatBlocks ns') g' st'.data := by
    refine blkG_ghosts (fun j hj => hg j (by simp [blkGhosts] at hj; omega)
      (by simp [blkGhosts] at hj; omega)) (Chunk.BlkG.perm hbk ?_)
    rw [hns']
    exact List.perm_append_comm.trans (flatBlocks_insCfg (e := e) hl hX (by omega)).symm
  have hvo' : VecsOk ns' (w - 1 - loW cj) :=
    vecsOk_insCfg hl hX hvo (by omega) ⟨hcx.mid.2.2.1, hcx.mid.2.2.2⟩
  have hP' : PPG rt r cj w g' st'.data := by
    refine ⟨ns', insUpd X pi e nR.a nT, v, ⟨hbk', hcj, ?_, ?_, hlo.le, hhi, ?_, ?_, ?_,
      hvo'.mono (by omega)⟩, hlo, hvo', List.mem_map_of_mem hcx.hT, ?_, ?_, ?_⟩
    · rw [hg 67 (by decide) (by decide)]; exact h67
    · rw [hg 72 (by decide) (by decide), hg 31 (by decide) (by decide)]; exact h72
    · rw [hg 74 (by decide) (by decide), hg 31 (by decide) (by decide)]; exact h74
    · rw [hg 69 (by decide) (by decide), hg 70 (by decide) (by decide), h71']
      exact .inr ⟨hlinks, hnodes, by rw [hns', entries_insCfg hl hX (by omega), ← hcx.ent]⟩
    · rw [h71']; omega
    · rw [insUpd_a, hg 80 (by decide) (by decide)]; exact hcx.hTa
    · rw [insUpd_vals hTX, hg 79 (by decide) (by decide)]; exact hcx.hTv
    · rw [e85, hg 80 (by decide) (by decide), hg 79 (by decide) (by decide)]
  -- the function's blocks
  have hrt := hbk.2.2.2.2.2.2.2.2.2.2.2
  have hrt0 := hrt
  obtain ⟨-, σ, -, -, -, -, ⟨-, how⟩, -, -⟩ := hrt0
  have hflat : ∀ y ∈ flatBlocks ns, y ∈ (g 31, 128 * r.prog.length) ::
      bytecodeBlocks st'.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++
        (flatBlocks ns ++ vecBlock 2 (g 91).toNat (g 92).toNat) := fun y hy =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hy))
  have hnw : ∀ y ∈ flatBlocks ns, NoWrap y.1 y.2 := fun y hy => by
    obtain ⟨_, -, -, hnw', -⟩ := nb_block hrt (hflat y hy)
    exact hnw'
  have hheap : ∀ a, InRegions (flatBlocks ns) a → Hp r.σ0 r.m0 g' a := by
    rintro a ⟨y, hy, hin⟩
    obtain ⟨t, ht, rfl⟩ := Coll.off_of_inRange (hnw y hy) hin
    exact (how _ (hflat y hy)).2.2 t ht
  refine .done _ ⟨g', hA.next (B := PG) hm hpc (σ := σPG) (p := 11) hal.ok ?_
    (fun q hq => ?_) (fun q hq => by cases hq) (fun a h => ?_) hP'⟩
  · -- the entry's `Vec`: fresh, in `nT`'s block
    have hTs := nT.size_ge
    have hTn : nT ∈ ns := hcx.hT
    have hi11 : (g 79).toNat < 11 := by
      have := (hcx.at0 nT hTn).1
      have := (List.getElem?_eq_some_iff.mp hcx.hTv).1
      omega
    have hrtA := hcx.base.1.2.2.2.2.2.2.2.2.2.2.2
    have hbA : Coll.BaseOk (KL pi n) = true := by
      simp only [Coll.BaseOk, Bool.and_eq_true, beq_iff_eq]; exact ⟨take_rs rfl, rfl⟩
    refine Coll.fresh_blk hr.2 hS hA hbA (B := PG) rfl (by decide)
      (base_regions (take_rs rfl) rfl fun x hx => by
        have := baseRs_lt26 x hx
        exact hg x.1 (by omega) (by omega))
      hrtA (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _
        (node_mem_flat hTn))))
      (o := 96 + 24 * (g 79).toNat) (n := 24) (by simp only; omega) (by decide) ?_
      (hm.kept_ro hA.wf)
    show some (g' 85, 24) = _
    rw [e85, hcx.hTa]
  · change q ∈ [(entS, 11, (-96 : Int))] at hq
    rw [List.mem_singleton] at hq
    subst hq
    show entS.eval (PG.envAt r.k g' st'.data) =
      (PG.envAt r.k g' st'.data).base 11 + BitVec.ofInt 64 (-96)
    rw [Env.base_eq (env := PG.envAt r.k g' st'.data) (b := g' 85) (n := 24) rfl]
    have hE : entS.eval (PG.envAt r.k g' st'.data) = entS.eval env := by
      show BinOp.apply .add .W64 (g' 80) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g' 79)
          (BinOp.apply .mul .W64 (g' 79) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8)) =
        BinOp.apply .add .W64 (g 80) (BinOp.apply .mul .W64 (BinOp.apply .add .W64 (g 79)
          (BinOp.apply .mul .W64 (g 79) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 8))
      rw [show g' 80 = g 80 from hg 80 (by decide) (by decide),
        show g' 79 = g 79 from hg 79 (by decide) (by decide)]
    have h85 : g' 85 = entS.eval env + BitVec.ofNat 64 96 := by
      show BinOp.apply .add .W64 _ _ = _
      rw [Chunk.add64]
      rfl
    rw [hE, h85, BitVec.add_assoc, show BitVec.ofNat 64 96 + BitVec.ofInt 64 (-96) = 0 by decide]
    exact (BitVec.add_zero _).symm
  · -- the leaf's writes: the frame (`PG`'s), the nodes (the heap)
    have hcov := hal.cov
    simp only [covH, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcov
    rcases h with h | h
    · obtain ⟨q, hqm, hrest⟩ := h
      rcases hcov q hqm with hc | hq11
      · exact .inl (covered_spec (g' := g') (fun _ _ => rfl) hc ⟨q, List.mem_singleton_self _, hrest⟩)
      · rcases List.mem_append.mp hqm with hqd | hql
        · simp only [KL, mk, dirty0, List.append_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hqd
          rcases hqd with rfl | rfl <;> simp at hq11
        · rcases hcls a ⟨q, hql, hrest⟩ with hf | hn'
          · exact .inl (covered_spec (g' := g') (fun _ _ => rfl)
              (by simpa using hcov (0, 0, fsz) (List.mem_append_right _ (List.mem_cons_self)))
              hf)
          · exact .inr (hheap a hn')
    · exact .inr h

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
