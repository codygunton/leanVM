module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.StepH
public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb.ChkXW

/-!
# A level of the climb: a full parent's split, its end

`xl_end`: from `XL pi` the walk writes the middle entry's key, the edge to the right half and the
half's length, reparents the right half and the half's children, then goes to the climb (`Cl`) one
level up when the split node `P` has a parent, or to a new root (`NR`). The no-split sentinel (the
middle entry's capacity `usize::MAX`) is dead: the capacity is below `2^63`.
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

/-- **The no-split sentinel is dead**: a capacity below `2^63` is not `usize::MAX`. -/
theorem c97_dead [Kraken.Labels] (env : Env) (h : (env.vars 97).toNat < 2 ^ 63) :
    c97.eval env ≠ true := by
  intro he
  have he' : env.vars 97 = BitVec.ofNat 64 18446744073709551615 := by
    have : CmpOp.apply .eq .W64 (env.vars 97) (BitVec.ofNat 64 18446744073709551615) = true := he
    rwa [Chunk.eq64, beq_iff_eq] at this
  have hN : (BitVec.ofNat 64 18446744073709551615).toNat = 18446744073709551615 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
  rw [he', hN] at h
  exact absurd h (by decide)

/-- The parent test: the split node's `parent` word is `0`. -/
theorem cpar_eval [Kraken.Labels] (env : Env) :
    cpar.eval env = (env.load 11 0 8 == BitVec.ofNat 64 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 11 0 8) (env.load 11 0 8))
    (BitVec.ofNat 64 0) = _
  rw [Chunk.and64, Chunk.eq64]

section
variable {ns : List FNode} {root : BitVec 64} {H : Nat} {D : BitVec 64 → Prop} {X : FNode}
  {i : Nat} {e : Nat × Nat × Nat × Nat} {R : BitVec 64}

/-- A node not a child of `X`, not `R`, keeps its address, links up and height after the insert. -/
theorem insUpd_same (hl : LinksD ns root H D) (hX : X ∈ ns) {y : FNode} (hy : y ∈ ns)
    (hyR : y.a ≠ R) (hyp : y.p ≠ X.a) :
    (insUpd X i e R y).a = y.a ∧ (insUpd X i e R y).p = y.p ∧ (insUpd X i e R y).h = y.h := by
  by_cases h1 : y.a = X.a
  · obtain rfl := hl.eq_of_a hy hX h1
    unfold insUpd
    simp only [↓reduceIte, FNode.ins, and_self]
  · unfold insUpd; simp only [h1, hyR, ↓reduceIte]
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hyp h.1)]
    exact ⟨rfl, rfl, rfl⟩

end

theorem gOf_add1 [Kraken.Labels] {σ : List (Nat × Sym)} {env : Env} {j : Nat}
    (h : σ.lookup j = some (.bin .add .W64 (.var j) (.lit 1))) : gOf σ env j = env.vars j + 1#64 := by
  rw [Coll.gOf_some h]
  show BinOp.apply .add .W64 (env.vars j) (BitVec.ofNat 64 1) = _
  rw [Chunk.add64]

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- **The split's end**: to the climb one level up, or to a new root. -/
theorem xl_end (hr : r.Ok rt S) (hS : fsz ≤ S) {cj w pi h H : Nat} (hpi : pi < 12)
    (hok : okF pi = true) {c91 c92 c95 c96 c97 c98 c99 c100 : BitVec 64}
    (hmid : MidV cj w c97 c99) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S (XL pi) (QI rt r cj w (exF c91 c92 c97 c98) 1 (fun a ↦ a = c95 ∨ a = c96) (xbOf pi)
      (sxlen pi) (sidx pi) (insF (sidx pi) (sxlen pi)) (EF c91 c92 c95 c96 c97 c98 c99 c100 h H))
      g st) :
    Eventually (step1 Host.exe) (fun st' ↦
      r.In S Cl (fun g d ↦ PC rt r cj w g d ∧ (g 90).toNat = h + 1 ∧ (g 70).toNat = H) st' ∨
        r.In S NR (PNR rt r cj w) st') st := by
  simp only [okF, Bool.and_eq_true] at hok
  obtain ⟨l0, l1, l2, hw, hP⟩ := m3_spec hok.2
  obtain ⟨l0', l1', l2', hw', hXW⟩ := m3_spec (okXW_all pi hpi)
  rw [hw] at hw'
  simp only [Option.some.injEq, List.cons.injEq, and_true] at hw'
  obtain ⟨-, h1e, -⟩ := hw'
  rw [← h1e] at hXW
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hP
  obtain ⟨⟨⟨⟨⟨⟨hd0, hl1⟩, hc1⟩, hl2⟩, hc2⟩, hS12⟩, hend⟩ := hP
  have hal1 := atLeaf_sound hl1
  have hal2 := atLeaf_sound hl2
  have hsl := sidx_le pi hpi
  set i := sidx pi with hidef
  set L := sxlen pi with hLdef
  let env := (XL pi).envAt r.k g st.data
  -- the context
  obtain ⟨ns, nR, nT, v, d0, X, hQ⟩ := hA.p
  obtain ⟨hcx, hX, hXa, hXL, hiL, hL, hXh, hRh, hag, hmap, hE⟩ := id hQ
  obtain ⟨e95, e96, e97, e98, e99, e100, ⟨PL, hPL, hPLa, hPLh⟩, ⟨NN, hNN, hNNa, hNNp, hNNh⟩, -,
    h9669, h8996, h90, h70, hXhh, e91, e92⟩ := hE
  rw [gQ_lt (by decide)] at e95 e96 e97 e98 e99 e100 hPLa hNNa h90 h70 e91 e92
  rw [gQ_lt (by decide), gQ_lt (by decide)] at h9669 h8996
  have hl := hcx.links
  have hb := hcx.base.1
  have hrt := hb.2.2.2.2.2.2.2.2.2.2.2
  have hrt0 := hrt
  obtain ⟨-, σr, hrtσ, -, -, -, ⟨hnd, how⟩, hnf, -⟩ := hrt0
  set nb := (g 31, 128 * r.prog.length) ::
    bytecodeBlocks st.data.dmem (nBlk r.prog.length) (g 65).toNat cj ++
      (flatBlocks ns ++ exF c91 c92 c97 c98) with hnb
  have hnode : ∀ y ∈ ns, (y.a, y.size) ∈ nb := fun y hy =>
    List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ (node_mem_flat hy)))
  have hnw : ∀ y ∈ ns, NoWrap y.a y.size := fun y hy => by
    obtain ⟨_, -, -, hnw', -⟩ := nb_block hrt (hnode y hy)
    exact hnw'
  have hheap : ∀ a, InRegions (flatBlocks ns) a → ∀ g'', Hp r.σ0 r.m0 g'' a := by
    rintro a ⟨y, hy, hin⟩ g''
    have hy' : y ∈ nb := List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ hy))
    obtain ⟨_, -, -, hnw', -⟩ := nb_block hrt hy'
    obtain ⟨t, ht, rfl⟩ := Coll.off_of_inRange hnw' hin
    exact (how _ hy').2.2 t ht
  have hX0 := hl.ne0 X hX
  have hRa := hcx.hRa
  have hRX : nR.a ≠ X.a := fun he => by rw [hl.eq_of_a hcx.hR hX he] at hRh; omega
  have hPLp : PL.p ≠ X.a := hl.p_ne_of_h hX hPL (by omega)
  have hPLR : PL.a ≠ nR.a := fun he => by rw [hl.eq_of_a hPL hcx.hR he] at hPLh; omega
  have hNNR : NN.a ≠ nR.a := fun he => by rw [hl.eq_of_a hNN hcx.hR he] at hNNh; omega
  have hNNp' : NN.p ≠ X.a := by rw [hNNp]; exact hX0.symm
  have hTX : nT.a ≠ X.a := fun he => by
    have := hcx.hTh; rw [hl.eq_of_a hcx.hT hX he] at this; omega
  have hins : insOk (dropF (insF i L) (insRs i)) i L = true := okI_all L hsl.2 i (by omega)
  -- the split node's `parent`, read from its bytes
  have hreg11 : env.regions[11]? = some (PL.a, 464) := by rw [hPLa]; rfl
  have hPLu : UsizeAt st.data.dmem (off PL.a 0) PL.p.toNat := by
    have hat := (hcx.at0 PL hPL).2.2.1
    have hat' : UsizeAt d0 (off PL.a 0) PL.p.toNat := by
      simpa only [off, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hat
    by_cases hXP : PL.a = X.a
    · obtain rfl := hl.eq_of_a hPL hX hXP
      exact usize_xmap hmap (o1 := 0) (o2 := 0) (by omega) (fun t ht => by
        simp only [insOk, Bool.and_eq_true] at hins
        exact dropF_some (winOk_spec hins.1.2 t ht)) hat'
    · exact usize_win hat' fun t _ ht =>
        hag PL hPL hXP _ (List.mem_singleton_self _) t (by have := PL.size_ge; omega)
  have hload : env.load 11 0 8 = PL.p := by
    rw [load_usize hreg11 (by simpa only [off, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using
      (show UsizeAt env.mem0 (off PL.a 0) PL.p.toNat from hPLu)),
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  -- the insert's nodes
  set e := eOf g with hedef
  set ns' := insCfg ns X i e nR.a with hns'
  have hel : X.edges.length = L + 1 := by rw [((hcx.at0 X hX).2.2.2.2.2.2 hXh).1, hXL]
  have hlD : LinksD ns' (g 69) (g 70).toNat (fun a ↦ a = c95 ∨ a = c96) :=
    insCfg_links hl hX hcx.hR hcx.hRp hRh (fun h => hcx.hR69 (hRa.symm.trans h)) (by omega)
  have hlX : LinksX ns' (g 69) (g 70).toNat (g 96) := hlD.toX fun n hn hp hD => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    rw [insUpd_a] at hD ⊢
    rcases hD with hD | hD
    · obtain rfl := hl.eq_of_a hm hcx.hR (hD.trans (e95.symm.trans hRa.symm))
      rw [insUpd_R hRX] at hp
      exact absurd hp hX0
    · exact .inr (hD.trans e96.symm)
  obtain ⟨hPLa', hPLp', hPLh'⟩ := insUpd_same (i := i) (e := e) hl hX hPL hPLR hPLp
  obtain ⟨hNNa', hNNp'', hNNh'⟩ := insUpd_same (i := i) (e := e) hl hX hNN hNNR hNNp'
  have hPLm : insUpd X i e nR.a PL ∈ ns' := List.mem_map_of_mem hPL
  have hNNm : insUpd X i e nR.a NN ∈ ns' := List.mem_map_of_mem hNN
  have hTm : insUpd X i e nR.a nT ∈ ns' := List.mem_map_of_mem hcx.hT
  have hTh' := (insUpd_edges (i := i) (e := e) (Rn := nR) hTX).1
  have hent : entries ns' = (g 71).toNat := by
    rw [hns', entries_insCfg hl hX (by omega)]; exact hcx.ent
  obtain ⟨-, hcj, h67, h72, hlo, hhi, h74, h71, hvo⟩ := hcx.base
  have hvo' : VecsOk ns' (w - 1 - loW cj) :=
    vecsOk_insCfg hl hX hvo (by omega) ⟨hcx.mid.2.2.1, hcx.mid.2.2.2⟩
  have hperm : (flatBlocks ns ++ exF c91 c92 c97 c98).Perm
      (flatBlocks ns' ++ vecBlock 2 c97.toNat c98.toNat) := by
    have h1 := flatBlocks_insCfg (i := i) (e := e) (Rn := nR) hl hX (by omega)
    rw [← hns'] at h1
    rw [show e.2.1 = c91.toNat by simp [hedef, eOf, e91],
      show e.2.2.1 = c92.toNat by simp [hedef, eOf, e92]] at h1
    rw [List.perm_iff_count] at h1 ⊢
    intro b
    have := h1 b
    simp only [exF, List.count_append] at this ⊢
    omega
  -- after the leaf (either one, the same state)
  have hS2 : l2.S = l1.S := hS12.symm
  have post : ∀ {st' : MachineState}, Match env l1.S st'.data →
      (∀ m ∈ ns', m.At st'.data.dmem) ∧
      BlkG rt r cj (flatBlocks ns' ++ vecBlock 2 c97.toNat c98.toNat) g st'.data ∧
      (∀ a, InLim env (limXL pi) a → InLim env [(0, 0, fsz)] a ∨ ∀ g'', Hp r.σ0 r.m0 g'' a) := by
    intro st' hm
    obtain ⟨hnodes, hbk, hcls⟩ := ins_final hr hS (take_rs rfl) hA hQ (rX := sxr pi) (rR := 12)
      (r0 := 14) (xl_sxr pi) rfl (fun j hj => xl_ch hj) rfl hins hm hXW hend
    refine ⟨hnodes, Chunk.BlkG.perm hbk hperm, fun a h => ?_⟩
    obtain ⟨q, hq, hrest⟩ := h
    by_cases hqi : q ∈ insLim (sxr pi) 12 14 (L - i)
    · exact (hcls a ⟨q, hqi, hrest⟩).imp id (hheap a)
    · -- the other half's region
      have hq' : q = (11, 0, 464) ∨ q = (13, 0, 464) := by
        simp only [limXL, insLim, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq hqi
        unfold sxr at hqi; split at hqi <;> simp_all
      obtain ⟨b, sz, hbq, h1, h2⟩ := hrest
      refine .inr (hheap a ?_)
      rcases hq' with rfl | rfl
      · rw [hreg11, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        simp only at h1 h2
        exact ⟨(PL.a, PL.size), node_mem_flat hPL, (inRange_iff (hnw PL hPL)).mpr
          ⟨by omega, by rw [size_int (by omega)]; omega⟩⟩
      · have : env.regions[13]? = some (NN.a, 464) := by rw [hNNa]; rfl
        rw [this, Option.some.injEq, Prod.mk.injEq] at hbq
        obtain ⟨rfl, rfl⟩ := hbq
        simp only at h1 h2
        exact ⟨(NN.a, NN.size), node_mem_flat hNN, (inRange_iff (hnw NN hNN)).mpr
          ⟨by omega, by rw [size_int (by omega)]; omega⟩⟩
  have hk : ∀ {st' : MachineState} {Sy : SState}, Match env Sy st'.data →
      Kept st.data.dmem st'.data.dmem := fun hm => hm.kept_ro hA.wf
  have hbaseOk : Coll.BaseOk (XL pi) = true := by
    simp only [Coll.BaseOk, Bool.and_eq_true, beq_iff_eq]; exact ⟨take_rs rfl, rfl⟩
  have hnodeb : ∀ y ∈ ns, (y.a, y.size) ∈ flatBlocks ns := fun y hy => node_mem_flat hy
  -- the covering of the leaf's writes, for `B`
  have hcovB : ∀ {B : Cut2} {σ : List (Nat × Sym)} {st' : MachineState},
      Match env l1.S st'.data → covH σ (XL pi) B (limXL pi) = true → ∀ a,
      InLim env ((XL pi).dirty ++ limXL pi) a ∨ Hp r.σ0 r.m0 g a →
      InLim (B.envAt r.k (gOf σ env) st'.data) B.dirty a ∨ Hp r.σ0 r.m0 (gOf σ env) a := by
    intro B σ st' hm hcov a h
    simp only [covH, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hcov
    rcases h with h | h
    · obtain ⟨q, hqm, hrest⟩ := h
      rcases hcov q hqm with hcq | hq11
      · exact .inl (covered_spec (g' := gOf σ env) (fun _ _ => rfl) hcq
          ⟨q, List.mem_singleton_self _, hrest⟩)
      · rcases List.mem_append.mp hqm with hqd | hql
        · simp only [XL, mk, dirty0, List.append_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hqd
          rcases hqd with rfl | rfl <;> simp at hq11
        · rcases (post hm).2.2 a ⟨q, hql, hrest⟩ with hf | hh
          · exact .inl (covered_spec (g' := gOf σ env) (fun _ _ => rfl)
              (by simpa using hcov (0, 0, fsz) (List.mem_append_right _ List.mem_cons_self)) hf)
          · exact .inr (hh _)
    · exact .inr h
  have hlowσ : ∀ {σ : List (Nat × Sym)}, (∀ q ∈ σ, 87 < q.1) → ∀ j ≤ 87, gOf σ env j = g j :=
    fun hσ j hj => Coll.gOf_none (lookup_gt hσ hj)
  have hbase : ∀ {B : Cut2} {σ : List (Nat × Sym)}, B.rs.take 11 = baseRs → (∀ q ∈ σ, 87 < q.1) →
      ∀ j < 11, (B.regions (gOf σ env))[j]? = ((XL pi).regions g)[j]? := fun hB hσ =>
    base_regions (take_rs rfl) hB fun x hx => hlowσ hσ x.1 (by have := baseRs_lt26 x hx; omega)
  -- the PBase of the climb's facts at `g'`
  have hpb : ∀ {σ : List (Nat × Sym)} {st' : MachineState}, (∀ q ∈ σ, 87 < q.1) →
      gOf σ env 91 = g 97 → gOf σ env 92 = g 98 → Match env l1.S st'.data →
      PBase rt r cj w ns' (vecBlock 2 (gOf σ env 91).toNat (gOf σ env 92).toNat) (gOf σ env) st'.data
      := by
    intro σ st' hσ h91 h92 hm
    have hg := hlowσ hσ
    rw [h91, h92, e97, e98]
    refine ⟨blkG_ghosts (fun j hj => hg j (by simp [blkGhosts] at hj; omega)) (post hm).2.1, hcj,
      ?_, ?_, hlo, hhi, ?_, ?_, hvo'.mono (by omega)⟩
    · rw [hg 67 (by omega)]; exact h67
    · rw [hg 72 (by omega), hg 31 (by omega)]; exact h72
    · rw [hg 74 (by omega), hg 31 (by omega)]; exact h74
    · rw [hg 71 (by omega)]; exact h71
  -- the nodes, the key's entry, the left and right halves, by the ghosts
  have hT1 : (insUpd X i e nR.a nT).a = g 80 := by rw [insUpd_a]; exact hcx.hTa
  have hT2 : (insUpd X i e nR.a nT).vals[(g 79).toNat]? = some v := by
    rw [insUpd_vals hTX]; exact hcx.hTv
  have hT3 : (insUpd X i e nR.a nT).h = 0 := by rw [hTh']; exact hcx.hTh
  have hmidok : ∀ {σ : List (Nat × Sym)}, gOf σ env 91 = g 97 → gOf σ env 93 = g 99 →
      MidOk cj w (gOf σ env) := fun h91 h93 => by
    unfold MidOk; rw [h91, h93, e97, e99]
    exact ⟨hmid.1, hmid.2.1, hmid.2.2.1, hmid.2.2.2⟩
  refine At2.walk hr.1 hA hw ⟨by
      show Stop.RetOk _ _ l0.stop
      simp only [deadLeaf, Bool.and_eq_true, decide_eq_true_eq] at hd0
      rw [hd0.1]; trivial,
    by show Stop.RetOk _ _ l1.stop; rw [hal1.stop]; trivial,
    by show Stop.RetOk _ _ l2.stop; rw [hal2.stop]; trivial, trivial⟩ ⟨fun st' ⟨_, hc, _⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the sentinel
    simp only [deadLeaf, Bool.and_eq_true, decide_eq_true_eq] at hd0
    exact absurd (allOf_mem hc _ hd0.2) (c97_dead env (by
      show (g 97).toNat < 2 ^ 63; rw [e97]; exact hmid.2.1))
  · -- to the climb: `P` has a parent
    rw [hal1.stop] at hpc
    obtain ⟨hnodes, -, -⟩ := post hm
    have hcp := allOf_mem hc _ hc1
    have hpar : PL.p ≠ 0 := by
      have : (SBool.not cpar).eval env = true := hcp
      simp only [SBool.eval, cpar_eval, hload, Bool.not_eq_true', beq_eq_false_iff_ne] at this
      exact this
    let g' := gOf σCl env
    have hσ : ∀ q ∈ σCl, 87 < q.1 := by
      intro q hq; simp only [σCl, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hHlt := hlX.height_lt hnodes
    have hlt : PL.h < (g 70).toNat := by
      have := hlX.h_lt_root hNNm (hNNa'.trans hNNa) hPLm (by rw [hPLp']; exact hpar)
        (by rw [hNNh', hPLh']; omega)
      rwa [hPLh'] at this
    have h90' : (g' 90).toNat = h + 1 := by
      show (gOf _ env 90).toNat = _
      rw [gOf_add1 rfl]
      show (g 90 + 1#64).toNat = _
      rw [toNat_add_one (by omega), h90]
    refine .done _ (.inl ⟨g', hA.next (B := Cl) hm hpc (σ := σCl) (p := 12) hal1.ok ?_
      (fun q hq => by cases hq) (fun q hq => by cases hq) (hcovB hm hal1.cov) ⟨?_, h90', ?_⟩⟩)
    · -- fresh: the split node's parent and the new node
      obtain ⟨Q, hQm, hQa, hQh, -⟩ := hl.up PL hPL hpar
      have hR : ∀ q b n', 11 ≤ q → (Cl.regions g')[q]? = some (b, n') →
          (q = 11 ∧ b = PL.a ∧ n' = 368) ∨ (q = 12 ∧ b = Q.a ∧ n' = 464) ∨
            (q = 13 ∧ b = NN.a ∧ n' = 368) := by
        intro q b n' hq hb'
        obtain ⟨x, hx, rfl, rfl⟩ := regions_extra (l := [(88, 368), (89, 464), (95, 368)]) rfl hb' hq
        have : q - 11 = 0 ∨ q - 11 = 1 ∨ q - 11 = 2 := by
          have := (List.getElem?_eq_some_iff.mp hx).1; simp at this; omega
        rcases this with h0 | h0 | h0 <;> rw [h0] at hx <;>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx <;>
          subst hx
        · exact .inl ⟨by omega, hPLa.symm, rfl⟩
        · exact .inr (.inl ⟨by omega, by
            show env.load 11 0 8 = Q.a; rw [hload, hQa], rfl⟩)
        · exact .inr (.inr ⟨by omega, hNNa.symm, rfl⟩)
      obtain ⟨blk, hblk, hinj⟩ := blk_of_nodes hl.nodup (R := Cl.regions g') (fun q b n' hq hb' => by
          rcases hR q b n' hq hb' with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
          · exact ⟨PL, hPL, rfl, PL.size_ge⟩
          · exact ⟨Q, hQm, rfl, by rw [size_int (by omega)]⟩
          · exact ⟨NN, hNN, rfl, NN.size_ge⟩)
        (fun q1 q2 b1 m1 b2 m2 h1 h2 hne hq1 hq2 => by
          have hPQ : PL.a ≠ Q.a := fun he => by
            rw [hl.eq_of_a hPL hQm he] at hQh; omega
          have hQN : Q.a ≠ NN.a := fun he => by
            rw [hl.eq_of_a hQm hNN he] at hQh; omega
          have hPN : PL.a ≠ NN.a := by rw [hPLa, hNNa]; exact h8996
          rcases hR q1 b1 m1 h1 hq1 with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
            rcases hR q2 b2 m2 h2 hq2 with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
          all_goals
            first
              | exact absurd rfl hne
              | exact hPQ
              | exact hPQ.symm
              | exact hQN
              | exact hQN.symm
              | exact hPN
              | exact hPN.symm)
      refine fresh_many hr.2 hS hA hbaseOk (p := 12) (by omega) (hbase rfl hσ) hrt blk
        (fun q b n' hq hb' => ?_) hinj (fun q hq hql => by
          simp only [show Cl.rs.length = 14 from rfl] at hql
          simp [Cl, mk]; omega) (hk hm)
      obtain ⟨h1, h2, h3⟩ := hblk q b n' hq hb'
      exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ h1)), h2, h3⟩
    · refine ⟨ns', insUpd X i e nR.a PL, insUpd X i e nR.a NN, insUpd X i e nR.a nT, v,
        hpb hσ rfl rfl hm, ?_, ?_, hnodes, hTm, hT1, hT2, hT3, hPLm, ?_, ?_, ?_, ?_, ?_, hNNm, ?_, ?_,
        ?_, ?_, hmidok rfl rfl⟩
      · show LinksX ns' (g 69) (g 70).toNat (g 96); exact hlX
      · show entries ns' = (g 71).toNat; exact hent
      · show _ = g 89; rw [hPLa', hPLa]
      · rw [h90', hPLh', hPLh]; exact hXhh
      · show _ = env.load 11 0 8; rw [hPLp', hload]
      · show env.load 11 0 8 ≠ 0; rw [hload]; exact hpar
      · rw [h90']; show _ < (g 70).toNat; omega
      · show _ = g 96; rw [hNNa', hNNa]
      · rw [h90', hNNh', hNNh]; exact hXhh
      · rw [hNNp'', hNNp]
      · show g 96 ≠ g 69; exact h9669
    · show (g 70).toNat = H; exact h70
  · -- to a new root: `P` is the root
    rw [hal2.stop] at hpc
    have hm1 : Match env l1.S st'.data := hS2 ▸ hm
    obtain ⟨hnodes, -, -⟩ := post hm1
    have hcp := allOf_mem hc _ hc2
    have hpar : PL.p = 0 := by
      have : (SBool.not cpar).eval env = false := hcp
      simp only [SBool.eval, cpar_eval, hload, Bool.not_eq_false', beq_iff_eq] at this
      exact this
    let g' := gOf σNR env
    have hσ : ∀ q ∈ σNR, 87 < q.1 := by
      intro q hq; simp only [σNR, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hHlt := hlX.height_lt hnodes
    have hroot : PL.a = g 69 := by
      rcases hlX.top _ hPLm (by rw [hPLp']; exact hpar) with h | h
      · rwa [hPLa'] at h
      · rw [hPLa', hPLa] at h; exact absurd h h8996
    have hPLH : PL.h = (g 70).toNat := by
      have := hlX.root_h hPLm (by rw [hPLa']; exact hroot)
      rwa [hPLh'] at this
    have h90' : (g' 90).toNat = h + 1 := by
      show (gOf _ env 90).toNat = _
      rw [gOf_add1 rfl]
      show (g 90 + 1#64).toNat = _
      rw [toNat_add_one (by omega), h90]
    refine .done _ (.inr ⟨g', hA.next (B := NR) hm hpc (σ := σNR) (p := 11)
      hal2.ok ?_ (fun q hq => by cases hq) (fun q hq => by cases hq)
      (hcovB hm1 hal2.cov) ?_⟩)
    · -- fresh: the old root and the new node
      have hR : ∀ q b n', 11 ≤ q → (NR.regions g')[q]? = some (b, n') →
          (q = 11 ∧ b = PL.a ∧ n' = 368) ∨ (q = 12 ∧ b = NN.a ∧ n' = 368) := by
        intro q b n' hq hb'
        obtain ⟨x, hx, rfl, rfl⟩ := regions_extra (l := [(69, 368), (95, 368)]) rfl hb' hq
        have : q - 11 = 0 ∨ q - 11 = 1 := by
          have := (List.getElem?_eq_some_iff.mp hx).1; simp at this; omega
        rcases this with h0 | h0 <;> rw [h0] at hx <;>
          simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hx <;>
          subst hx
        · exact .inl ⟨by omega, hroot.symm, rfl⟩
        · exact .inr ⟨by omega, hNNa.symm, rfl⟩
      obtain ⟨blk, hblk, hinj⟩ := blk_of_nodes hl.nodup (R := NR.regions g') (fun q b n' hq hb' => by
          rcases hR q b n' hq hb' with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
          · exact ⟨PL, hPL, rfl, PL.size_ge⟩
          · exact ⟨NN, hNN, rfl, NN.size_ge⟩)
        (fun q1 q2 b1 m1 b2 m2 h1 h2 hne hq1 hq2 => by
          have hPN : PL.a ≠ NN.a := by rw [hPLa, hNNa]; exact h8996
          rcases hR q1 b1 m1 h1 hq1 with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
            rcases hR q2 b2 m2 h2 hq2 with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩
          all_goals
            first
              | exact absurd rfl hne
              | exact hPN
              | exact hPN.symm)
      refine fresh_many hr.2 hS hA hbaseOk (p := 11) le_rfl (hbase rfl hσ) hrt blk
        (fun q b n' hq hb' => ?_) hinj (fun q hq hql => by
          simp only [show NR.rs.length = 13 from rfl] at hql
          simp [NR, mk]; omega) (hk hm)
      obtain ⟨h1, h2, h3⟩ := hblk q b n' hq hb'
      exact ⟨List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _ h1)), h2, h3⟩
    · refine ⟨ns', insUpd X i e nR.a PL, insUpd X i e nR.a NN, insUpd X i e nR.a nT, v,
        hpb hσ rfl rfl hm1, ?_, ?_, hnodes, hTm, hT1, hT2, hT3, hPLm, ?_, ?_, ?_, hNNm, ?_, ?_,
        ?_, ?_, hmidok rfl rfl⟩
      · show LinksX ns' (g 69) (g 70).toNat (g 96); exact hlX
      · show entries ns' = (g 71).toNat; exact hent
      · show _ = g 69; rw [hPLa', hroot]
      · rw [h90', hPLh', hPLh]; exact hXhh
      · apply BitVec.eq_of_toNat_eq
        rw [h90']; show _ = (g 70).toNat; omega
      · show _ = g 96; rw [hNNa', hNNa]
      · rw [h90', hNNh', hNNh]; exact hXhh
      · rw [hNNp'', hNNp]
      · show g 96 ≠ g 69; exact h9669

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Climb
