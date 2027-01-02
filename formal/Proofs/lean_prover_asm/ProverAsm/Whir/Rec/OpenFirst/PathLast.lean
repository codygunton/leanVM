module

public import ProverAsm.Whir.Rec.OpenLater.Back
public import ProverAsm.Whir.Rec.OpenFirst.State
import ProverAsm.Whir.Rec.OpenLater.Assemble
import ProverAsm.Heavy

/-!
# The openings of level 0: the state at block `_712`

`opened_zero_of`: the clauses of `AtOpened` from those of `AtQueried` and what the opening gave: the rows' scalars, and the transcript with the opening, its openings' vector in its old block or in a new one. The
blocks of the stack's commitment are gone.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Whir.Rec.OpenLater (vecBlock)
open ProverAsm.Model.Whir.Recursive (LevelState)
open ProverAsm.Model.Transcript (Holds)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges of the frame that the whole opening writes: `wroteO`, and the two words of the stack's `Vec`. -/
def wroteZ : List (Nat × Nat) := (448, 456) :: (664, 672) :: wroteO

/-- The held blocks that stay over the opening: all but the openings' old vector and the blocks of the stack's commitment. -/
def midBs (a : RecArgs) (m0 : MachineData) (pb : PsBufs) (own : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) := own.filter fun x ↦ x ≠ vecBlock pb ∧ x ∉ a.openedBlocks m0.dmem

end

public section

theorem mem_mid {a : RecArgs} {m0 : MachineData} {pb : PsBufs} {own : List (BitVec 64 × Nat)} {x : BitVec 64 × Nat} : x ∈ midBs a m0 pb own ↔ x ∈ own ∧ x ≠ vecBlock pb ∧ x ∉ a.openedBlocks m0.dmem := by simp [midBs]

/-- The blocks of a `ProverState`, the openings' vector apart. -/
theorem blocks_mem {pb : PsBufs} {x : BitVec 64 × Nat} : x ∈ pb.blocks ↔ 0 < x.2 ∧ (x = pb.proof ∨ x = vecBlock pb ∨ x ∈ pb.each) := by
  unfold PsBufs.blocks
  simp [and_comm]

private theorem nodup_last {α : Type} {B P P' mid : List α} {v r o : α} (h : (B ++ (P ++ P')).Nodup) (hm : ∀ b ∈ B ++ (P ++ P'), b ∈ mid) (hn : (v :: r :: o :: mid).Nodup) : (B ++ [r] ++ (P ++ v :: (P' ++ [o]))).Nodup := by
  have h1 : (∀ b ∈ B, b ∈ mid) ∧ (∀ b ∈ P, b ∈ mid) ∧ ∀ b ∈ P', b ∈ mid := ⟨fun b hb ↦ hm b (by simp [hb]), fun b hb ↦ hm b (by simp [hb]), fun b hb ↦ hm b (by simp [hb])⟩
  simp only [List.nodup_append, List.nodup_cons, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or] at h hn ⊢
  grind

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ σ1 σ5 : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs}
  {m0 m m5 : MachineData} {lines5 : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {level next : Whir.Level} {before s : LevelState} {z : List E} {qs : List Nat} {lam : E}

/-- What the names at the queries give: the buffers of the cut that stay, as blocks, are among `midBs`, and no two are one. -/
theorem zero_names {pb : PsBufs} {bufs : List (BitVec 64)} (hpos : ∀ b ∈ own, 0 < b.2) (hpb : ∀ b ∈ pb.blocks, b ∈ own)
    (hnames : (levelBufs m0 m ++ ((a.openedBlocks m0.dmem).map (·.1) ++ bufs) ++ pb.blocks.map (·.1)).Nodup) (hheld : ∀ q ∈ levelBufs m0 m ++ ((a.openedBlocks m0.dmem).map (·.1) ++ bufs), ∃ n, (q, n) ∈ own) :
    (∀ b ∈ own, b.1 ∈ levelBufs m0 m ++ bufs → b ∈ midBs a m0 pb own) ∧ (∀ b ∈ pb.blocks, b ≠ vecBlock pb → b ∈ midBs a m0 pb own) ∧
      ∃ B : List (BitVec 64 × Nat), B.map (·.1) = levelBufs m0 m ++ bufs ∧ (∀ b ∈ B, b ∈ midBs a m0 pb own) ∧ (B ++ ([pb.proof].filter (fun r ↦ 0 < r.2) ++ pb.each.filter fun r ↦ 0 < r.2)).Nodup := by
  have hn := hnames
  simp only [List.nodup_append, List.mem_append] at hn
  obtain ⟨⟨n1, ⟨n2, n3, n4⟩, n5⟩, n6, n7⟩ := hn
  have hA : ∀ b ∈ own, b.1 ∈ levelBufs m0 m ++ bufs → b ∈ midBs a m0 pb own := fun b hb hm ↦ by
    refine mem_mid.mpr ⟨hb, fun he ↦ ?_, fun ho ↦ ?_⟩
    · have hv : vecBlock pb ∈ pb.blocks := blocks_mem.mpr ⟨he ▸ hpos b hb, .inr (.inl rfl)⟩
      refine n7 b.1 ((List.mem_append.mp hm).imp_right .inr) _ (List.mem_map_of_mem hv) (by rw [he])
    · have ho := List.mem_map_of_mem (f := (·.1)) ho
      exact (List.mem_append.mp hm).elim (fun hm ↦ n5 _ hm _ (.inl ho) rfl) fun hm ↦ n4 _ ho _ hm rfl
  have hP : ∀ b ∈ pb.blocks, b ≠ vecBlock pb → b ∈ midBs a m0 pb own := fun b hb hv ↦
    mem_mid.mpr ⟨hpb b hb, hv, fun ho ↦ n7 _ (.inr (.inl (List.mem_map_of_mem ho))) _ (List.mem_map_of_mem hb) rfl⟩
  refine ⟨hA, hP, ?_⟩
  obtain ⟨B, hB1, hB2⟩ := exists_blocks (own := own) (ps := levelBufs m0 m ++ bufs) fun q hq ↦ hheld q (by
    rcases List.mem_append.mp hq with hq | hq <;> simp [hq])
  have hBm : ∀ b ∈ B, b ∈ midBs a m0 pb own := fun b hb ↦ hA b (hB2 b hb) (hB1 ▸ List.mem_map_of_mem hb)
  refine ⟨B, hB1, hBm, List.Nodup.of_map (·.1) ?_⟩
  have hsub : (B ++ ([pb.proof].filter (fun r ↦ 0 < r.2) ++ pb.each.filter fun r ↦ 0 < r.2)).map (·.1) |>.Sublist (levelBufs m0 m ++ ((a.openedBlocks m0.dmem).map (·.1) ++ bufs) ++ pb.blocks.map (·.1)) := by
    rw [List.map_append, hB1]
    refine ((List.Sublist.refl _).append (List.sublist_append_right _ _)).append (List.Sublist.map _ ?_)
    rw [← List.filter_append]
    exact List.Sublist.filter _ (((List.sublist_cons_self _ _).cons_cons _))
  exact hnames.sublist hsub

/-- **The state at block `_712` of level 0.** -/
theorem opened_zero_of {sp : Sponge} {pb : PsBufs} {bytes : List UInt8} {vp jp : BitVec 64} {jc : Nat} {v : BitVec 64 × Nat} {xs : List E}
    (h : AtQueried rt S σ T pool wp tb cell sc a m0 σ1 own 0 level next before s z qs lam m)
    (hps : Holds s.ps.fs sp) (hpb : ∀ b ∈ pb.blocks, b ∈ own) (hnames : (levelBufs m0 m ++ (openedBufs a m0 0 m ++ freshBufs m0 m ++ queryBufs m0 m) ++ pb.blocks.map (·.1)).Nodup)
    (hheld : ∀ q ∈ levelBufs m0 m ++ (openedBufs a m0 0 m ++ freshBufs m0 m ++ queryBufs m0 m), ∃ n, (q, n) ∈ own) (hN' : 0 < s.mu - next.fold + next.logInvRate)
    (hk : CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ5 lines5 ((v.1, 24 * v.2) :: (vp, 24 * (64 * qs.length)) :: (jp, jc) :: midBs a m0 pb own) m5)
    (hf : FrSame m0 recFrame (recFrame + 8 + 8) wroteZ m.dmem m5.dmem) (hs : OwnSame (midBs a m0 pb own) m.dmem m5.dmem)
    (hst : ProverStateAt m5.dmem a.ps sp s.ps.proof (s.ps.openings ++ [bytes]) ⟨pb.proof, v, pb.each ++ [(jp, jc)]⟩)
    (hxs : EsAt m5.dmem vp xs) (hxl : xs.length = 64 * qs.length) (h64 : 2 ^ level.fold = 64) (hql : 1 ≤ qs.length ∧ qs.length ≤ 1000)
    (hptr : FrWord m0 224 vp.toNat m5) (h448 : NoVec m0 448 664 560 m5) (h400 : FrWord m0 400 2 m5) (h432 : FrWord m0 432 0 m5) (h2560 : FrWord m0 2560 (eWord (oodSent s z) 2) m5)
    (h13 : (reg m5 .r13).toNat = 64 * qs.length) (h14 : (reg m5 .r14).toNat = 64 * qs.length) (h12 : reg m5 .r12 = 1) (h15 : reg m5 .r15 = fr m0 3136) :
    AtOpened rt S σ T pool wp tb cell sc a m0 σ5 ((v.1, 24 * v.2) :: (vp, 24 * (64 * qs.length)) :: (jp, jc) :: midBs a m0 pb own) 0 level next before { s with ps := s.ps.addMerkleOpening bytes } z qs lam xs m5 := by
  obtain ⟨mid, hmid⟩ : ∃ x, x = midBs a m0 pb own := ⟨_, rfl⟩
  obtain ⟨own5, hown5⟩ : ∃ x, x = (v.1, 24 * v.2) :: (vp, 24 * (64 * qs.length)) :: (jp, jc) :: mid := ⟨_, rfl⟩
  have hk0 := h.base.kept
  obtain ⟨lines1, hk1⟩ := hk0
  have hop : openedBufs a m0 0 m = (a.openedBlocks m0.dmem).map (·.1) := ite_eq_left rfl
  rw [hop, List.append_assoc ((a.openedBlocks m0.dmem).map (·.1))] at hnames hheld
  obtain ⟨n1, n2, B, hB1, hB2, hB3⟩ := zero_names (fun b hb ↦ (hk1.la.2.2 _ (hk1.own.live _ hb)).2.2.2.2.1) hpb hnames hheld
  rw [← hmid] at hk hs n1 n2 hB2
  rw [← hmid, ← hown5]
  rw [← hown5] at hk
  have hnd := own_nodup hk.own hk.la
  have hsub : ∀ b ∈ mid, b ∈ own5 := fun b hb ↦ by rw [hown5]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb))
  have hstay : Stays own mid (levelBufs m0 m ++ (freshBufs m0 m ++ queryBufs m0 m)) := n1
  have hrsp : rspOf m5 = rspOf m := hk.rsp.trans hk1.rsp.symm
  have e0 := levelBufs_same hf (by decide) (by decide)
  have e2 : freshBufs m0 m5 = freshBufs m0 m := by
    unfold freshBufs
    rw [frBuf_same hf (c := 2104) (p := 2112) (by decide) (by decide) (by decide) (by decide), laterBufs_same hf (o := 2688) (by decide) (by decide)]
  have e3 : queryBufs m0 m5 = queryBufs m0 m := by
    unfold queryBufs
    rw [frBuf_same hf (c := 1856) (p := 1864) (by decide) (by decide) (by decide) (by decide), frBuf_same hf (c := 2152) (p := 2160) (by decide) (by decide) (by decide) (by decide)]
  have hc0 : reg m5 .r13 ≠ 0 := fun h0 ↦ by
    rw [h0] at h13
    have h13 : 0 = 64 * qs.length := h13
    omega
  have hrw : BitVec.ofNat 64 (wordOf m5.dmem (fr m0 224) 8) = vp := by rw [hptr.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hv5 : (vp, 24 * (64 * qs.length)) ∈ own5 := by simp [hown5]
  have hj5 : (jp, jc) ∈ own5 := by simp [hown5]
  have hvl : 0 < v.2 := by
    have := hst.2.2.2.2.2.1
    rw [List.length_append, List.length_singleton] at this
    have : s.ps.openings.length + 1 ≤ v.2 := this
    omega
  have hocap : 0 < jc := (hk.la.2.2 _ (hk.own.live _ hj5)).2.2.2.2.1
  have hnew : (⟨pb.proof, v, pb.each ++ [(jp, jc)]⟩ : PsBufs).blocks = [pb.proof].filter (fun r ↦ 0 < r.2) ++ (v.1, 24 * v.2) :: (pb.each.filter (fun r ↦ 0 < r.2) ++ [(jp, jc)]) := by
    rw [ProverAsm.Whir.Rec.OpenLater.blocks_split hvl, List.filter_append, List.filter_cons_of_pos (a := (jp, jc)) (by exact decide_eq_true hocap), List.filter_nil]
  have hnp : ∀ b ∈ [pb.proof].filter (fun r ↦ 0 < r.2) ++ pb.each.filter (fun r ↦ 0 < r.2), b ∈ mid := fun b hb ↦ by
    have hb0 : 0 < b.2 ∧ (b = pb.proof ∨ b ∈ pb.each) := by
      rcases List.mem_append.mp hb with hb | hb <;> have := List.mem_filter.mp hb
      · exact ⟨of_decide_eq_true this.2, .inl (List.mem_singleton.mp this.1)⟩
      · exact ⟨of_decide_eq_true this.2, .inr this.1⟩
    refine n2 b (blocks_mem.mpr ⟨hb0.1, hb0.2.imp_right .inr⟩) fun he ↦ ?_
    have h0 : 0 < pb.openings.2 := by
      have h1 := hb0.1
      rw [he] at h1
      have h1 : 0 < 24 * pb.openings.2 := h1
      omega
    have hbn := List.Nodup.of_map _ (List.nodup_append.mp hnames).2.1
    rw [ProverAsm.Whir.Rec.OpenLater.blocks_split h0, List.nodup_middle] at hbn
    rw [he] at hb
    exact (List.nodup_cons.mp hbn).1 hb
  have hBB : ∀ b ∈ B ++ ([pb.proof].filter (fun r ↦ 0 < r.2) ++ pb.each.filter fun r ↦ 0 < r.2), b ∈ mid := fun b hb ↦ (List.mem_append.mp hb).elim (hB2 b) (hnp b)
  have hfin := nodup_last hB3 hBB (hown5 ▸ hnd)
  have hall : ∀ b ∈ B ++ [(vp, 24 * (64 * qs.length))] ++ ([pb.proof].filter (fun r ↦ 0 < r.2) ++ (v.1, 24 * v.2) :: (pb.each.filter (fun r ↦ 0 < r.2) ++ [(jp, jc)])), b ∈ own5 := fun b hb ↦ by
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with (hb | rfl) | hb | rfl | hb | rfl
    · exact hsub b (hB2 b hb)
    · exact hv5
    · exact hsub b (hnp b (List.mem_append_left _ hb))
    · simp [hown5]
    · exact hsub b (hnp b (List.mem_append_right _ hb))
    · exact hj5
  have hfinal := map_nodup hk.own hk.la hall hfin
  rw [List.map_append, List.map_append, hB1, ← hnew, List.map_singleton] at hfinal
  have hbufs : (if (0 : Nat) = 0 then [] else laterBufs m0 1680 m5) ++ freshBufs m0 m5 ++ queryBufs m0 m5 ++ (if reg m5 .r13 = 0 then [] else [BitVec.ofNat 64 (wordOf m5.dmem (fr m0 224) 8)]) =
      freshBufs m0 m ++ queryBufs m0 m ++ [vp] := by
    rw [ite_eq_left rfl, ite_eq_right hc0, e2, e3, hrw, List.nil_append]
  exact
    { base :=
        { kept := ⟨_, hk⟩
          fixed := fixed_keep hf h.base.fixed hrsp (by decide) (by decide)
          inTask := hf.frWord h.base.inTask (by decide) (by decide)
          transcript := by
            refine ⟨sp, _, hps, hst, fun b hb ↦ hall b (List.mem_append_right _ (hnew ▸ hb)), ?_, fun q hq ↦ ?_⟩
            · rw [hbufs, e0, ← List.append_assoc]
              exact hfinal
            · rw [hbufs, e0, ← List.append_assoc, ← hB1, show [vp] = [(vp, 24 * (64 * qs.length))].map (·.1) from rfl, ← List.map_append] at hq
              obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hq
              exact ⟨b.2, hall b (List.mem_append_left _ hb)⟩
          tables := tables_keep hf hs hsub h.base.tables h.base.capW (by decide) (by decide) (hstay.sub fun p hp ↦ List.mem_append_left _ hp)
          capW := h.base.capW.imp fun c hc ↦ ⟨hc.1, hf.frWord hc.2 (by decide) (by decide)⟩
          none := fun h0 ↦ hf.frWord (h.base.none h0) (by decide) (by decide) }
      opened := fun h0 ↦ absurd rfl h0
      sizes := sizes_keep hf ⟨h.sizes.size, h.sizes.log, h.sizes.lz, h.sizes.domain, h.sizes.next⟩ (by decide) (by decide)
      queried := queried_keep hf hs hsub h.queried hN' (by decide) (by decide) (hstay.sub fun p hp ↦ List.mem_append_right _ hp)
      freshRows := ⟨hf.frWord h.freshRows.1 (by decide) (by decide), hf.frWord h.freshRows.2 (by decide) (by decide)⟩
      noMsg := h448
      value0 := hf.frWord h.value0 (by decide) (by decide)
      value1 := hf.frWord h.value1 (by decide) (by decide)
      value2 := h2560
      len := by rw [hxl, h64]
      rowsLen := h14.trans hxl.symm
      rowsCap := by rw [h13, hxl]
      rowsAt := ⟨vp, hptr, hxs, .inr ⟨_, hv5, rfl, by show 24 * xs.length ≤ _; rw [hxl]⟩⟩
      span := ⟨h400, h432⟩
      one := h12
      r15 := h15 }

end

end

#guard_axioms opened_zero_of

end ProverAsm.Whir.Rec.OpenFirst
