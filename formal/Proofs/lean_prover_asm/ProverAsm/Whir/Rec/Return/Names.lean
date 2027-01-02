module

public import ProverAsm.Whir.Rec.Return.Frees
import all ProverAsm.Whir.Rec.OpenFirst.Whole
import ProverAsm.Commit.X64.Keep.PlanArith
import ProverAsm.Heavy

/-!
# The return: what there is to free (x86-64)

- `Tail`: what the return reads at block `_1381`: the words that name the blocks to free, and the transcript, whose blocks stay.
- `opened_lists`: the blocks of the commitment that a level opens, in the order of the frees.
- `tail_of_base`: `Tail` from the clauses that the cuts of a level share, before the weight is used up.
-/

namespace ProverAsm.Whir.Rec.Return

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights
open ProverAsm.Model.Transcript (ProverState Holds)
open ProverAsm.Model.Whir.Recursive (LevelState)
open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Compile

set_option linter.unusedSectionVars false

@[expose] public section

/-- **What the return reads at block `_1381`**, for the result `al` and the transcript `ps`: the tags `t1` and `t2` of a later commitment and of the stack's; the blocks to free: of a later commitment `Bo`, of
the stack's `Bz`, the stack's own `Bm`, of the weight and the polynomial `Bw`, which are there if `al` is not 0, and of the challenges `Br`. `K`: the transcript's blocks. -/
structure Tail (a : RecArgs) (m0 : MachineData) (ps : ProverState) (al t1 t2 : Nat) (Bo Bz Bm Bw Br K : List (BitVec 64 × Nat)) (m : MachineData) : Prop where
  tag1 : FrWord m0 1680 t1 m
  tag2 : FrWord m0 72 t2 m
  opened : ComNames comL m0 t1 (Bo.map (·.1)) m
  stack : ComNames comZ m0 t2 (Bz.map (·.1)) m
  msg : Bm.map (·.1) = frBuf m0 448 664 m
  tables : al ≠ 0 ∧ Bw.map (·.1) = frBuf m0 184 464 m ++ frBuf m0 496 504 m ∨ al = 0 ∧ Bw = []
  rs : Br.map (·.1) = frBuf m0 688 696 m
  transcript : TranscriptAt K a.ps ps m

/-- The blocks that the return has at block `_1381`, in the order of the frees. -/
def tailOwn (Bo Bz Bm Bw Br K : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) := Bo ++ (Bz ++ (Bm ++ (Bw ++ (Br ++ K))))

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E} {m0 m m' : MachineData}
  {lines : Nat → BitVec 64 × Nat} {own D K Bo Bz Bm Bw Br : List (BitVec 64 × Nat)} {i n t1 t2 al : Nat} {ps : ProverState} {level : Whir.Level} {before s : LevelState} {X : List (BitVec 64)}

omit [Host] in
theorem ComNames.same {c : ComFrees} (hc : c = comL ∨ c = comZ) {t : Nat} {ns : List (BitVec 64)} (h : ComNames c m0 t ns m) (hf : FrSame m0 recFrame frN [] m.dmem m'.dmem) : ComNames c m0 t ns m' := by
  have e : ∀ {c p : Nat}, c + 8 ≤ frN → p + 8 ≤ frN → frBuf m0 c p m' = frBuf m0 c p m := fun h1 h2 ↦ frBuf_same hf rfl rfl h1 h2
  rcases hc with rfl | rfl <;> refine h.imp_left fun h ↦ ⟨h.1, h.2.trans ?_⟩
  · simp only [comL]
    rw [e (by decide) (by decide), e (by decide) (by decide), e (by decide) (by decide), e (by decide) (by decide)]
  · simp only [comZ]
    rw [e (by decide) (by decide), e (by decide) (by decide), e (by decide) (by decide), e (by decide) (by decide)]

omit [Host] in
theorem comZ_of {t : Nat} {ns : List (BitVec 64)} (ht : t < 3) (h : ns = frBuf m0 912 816 m ++ (frBuf m0 896 824 m ++ ((if t = 2 then [] else frBuf m0 592 808 m) ++ frBuf m0 904 208 m))) : ComNames comZ m0 t ns m := .inl ⟨ht, h⟩

omit [Host] in
theorem comL_of {t : Nat} {ns : List (BitVec 64)} (ht : t < 2) (h : ns = frBuf m0 1752 1760 m ++ (frBuf m0 1776 1784 m ++ (frBuf m0 1728 1736 m ++ frBuf m0 1800 1808 m))) : ComNames comL m0 t ns m :=
  .inl ⟨by omega, by rw [h, ite_eq_right (by omega)]; rfl⟩

omit [Host] in
theorem com_none (c : ComFrees) : ComNames c m0 (2 ^ 64 - 1) [] m := .inr ⟨rfl, rfl⟩

/-- **A step that frees or calls** keeps what the return reads. -/
theorem Tail.move (h : Tail a m0 ps al t1 t2 Bo Bz Bm Bw Br K m) (M : Mid rt S σ T pool wp tb cell sc (a.owned ++ a.psBufs.blocks) a.ps m0 m.dmem K recFrame σ' lines D [] m') : Tail a m0 ps al t1 t2 Bo Bz Bm Bw Br K m' := by
  have e : ∀ {c p : Nat}, c + 8 ≤ frN → p + 8 ≤ frN → frBuf m0 c p m' = frBuf m0 c p m := fun h1 h2 ↦ frBuf_same M.frame rfl rfl h1 h2
  obtain ⟨sp, bufs, q1, q2, q3⟩ := h.transcript
  exact ⟨M.word h.tag1 rfl (by decide), M.word h.tag2 rfl (by decide), h.opened.same (.inl rfl) M.frame, h.stack.same (.inr rfl) M.frame, h.msg.trans (e (by decide) (by decide)).symm,
    h.tables.imp_left fun h ↦ ⟨h.1, by rw [h.2, e (by decide) (by decide), e (by decide) (by decide)]⟩, h.rs.trans (e (by decide) (by decide)).symm,
    ⟨sp, bufs, q1, Eqs.proverState (Eqs.ofOwn M.held (.inr ⟨_, List.mem_cons_self, rfl, Nat.le_refl _⟩)) M.same q3 q2, q3⟩⟩

/-- The result for level `0`, from the two lists of the stack's blocks. -/
theorem opened_pack {t2 : Nat} {Bz Bm : List (BitVec 64 × Nat)} (hn : FrWord m0 1680 (2 ^ 64 - 1) m) (tag : FrWord m0 72 t2 m) (h1 : ComNames comZ m0 t2 (Bz.map (·.1)) m) (h2 : Bm.map (·.1) = frBuf m0 448 664 m)
    (h3 : (Bz ++ Bm).Nodup) (h4 : ∀ b ∈ Bz ++ Bm, b ∈ own ∧ b.1 ∈ openedBufs a m0 0 m) :
    ∃ (t1 t2 : Nat) (Bo Bz Bm : List (BitVec 64 × Nat)), FrWord m0 1680 t1 m ∧ FrWord m0 72 t2 m ∧ ComNames comL m0 t1 (Bo.map (·.1)) m ∧
      ComNames comZ m0 t2 (Bz.map (·.1)) m ∧ Bm.map (·.1) = frBuf m0 448 664 m ∧ (Bo ++ (Bz ++ Bm)).Nodup ∧ ∀ b ∈ Bo ++ (Bz ++ Bm), b ∈ own ∧ b.1 ∈ openedBufs a m0 0 m :=
  ⟨2 ^ 64 - 1, t2, [], Bz, Bm, hn, tag, com_none comL, h1, h2, h3, h4⟩

/-- **The blocks of the stack's commitment**, in the order of the frees, with empty later ones. -/
theorem opened_zero (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hfx : RecFixed a m0 m) (hn : FrWord m0 1680 (2 ^ 64 - 1) m) (h : RecOpened a m0 own 0 level before n m) :
    ∃ (t1 t2 : Nat) (Bo Bz Bm : List (BitVec 64 × Nat)), FrWord m0 1680 t1 m ∧ FrWord m0 72 t2 m ∧ ComNames comL m0 t1 (Bo.map (·.1)) m ∧
      ComNames comZ m0 t2 (Bz.map (·.1)) m ∧ Bm.map (·.1) = frBuf m0 448 664 m ∧ (Bo ++ (Bz ++ Bm)).Nodup ∧ ∀ b ∈ Bo ++ (Bz ++ Bm), b ∈ own ∧ b.1 ∈ openedBufs a m0 0 m := by
  have hop : openedBufs a m0 0 m = (a.openedBlocks m0.dmem).map (·.1) := ite_eq_left rfl
  have hheld' := h.held
  unfold OpenedHeld at hheld'
  rw [ite_eq_left rfl] at hheld'
  obtain ⟨-, -, hob⟩ := hheld'
  have hpd := hE.pre.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have wit : ∀ {o d : Nat}, (o, d) ∈ recWitnessWords → FrWord m0 o (OpenFirst.dw a m0 d) m := fun {o d} hm ↦ by
    have := hfx.witness _ hm
    rw [hfx.rsp] at this
    exact this
  have ht3 : wordOf m0.dmem a.data 8 < 3 := by
    obtain ⟨⟨-, -, -, _, _, -, -, -, -, hc⟩, -⟩ := hpd
    rcases hc with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ <;> rw [usize_word h0] <;> decide
  have e72 : OpenFirst.dw a m0 80 = a.dataBufs.ev.toNat := by
    obtain ⟨-, ⟨⟨⟨_, -, h8, -⟩, -⟩, -⟩, -⟩ := hpd
    rw [OpenFirst.off_off] at h8
    exact usize_word h8
  have e96 : OpenFirst.dw a m0 104 = a.dataBufs.tb.toNat := by
    obtain ⟨-, ⟨-, ⟨_, -, h8, -⟩, -⟩, -⟩ := hpd
    rw [OpenFirst.off_off, OpenFirst.off_off] at h8
    exact usize_word h8
  have e120 : OpenFirst.dw a m0 128 = a.dataBufs.nodes.toNat := by
    obtain ⟨-, -, ⟨⟨_, -, h8, -⟩, -⟩, -⟩ := hpd
    rw [OpenFirst.off_off] at h8
    exact usize_word h8
  have ofn : ∀ x : BitVec 64, BitVec.ofNat 64 x.toNat = x := fun x ↦ by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have mk : ∀ {c p x y k : Nat} {q : BitVec 64}, FrWord m0 c x m → FrWord m0 p y m → BitVec.ofNat 64 y = q → (OpenFirst.optB x q k).map (·.1) = frBuf m0 c p m := fun {c p x y k q} h1 h2 e ↦ by
    unfold frBuf bufAt OpenFirst.optB
    rw [h1.2, h2.2, e]
    split <;> rfl
  have tag := h.tag
  rw [ite_eq_left rfl] at tag
  obtain ⟨d1, d2⟩ := OpenFirst.drop_blocks (m0 := m0) hE
  unfold OpenFirst.dropBs at d1 d2
  refine opened_pack hn tag (Bz := OpenFirst.optB (OpenFirst.dw a m0 72) a.dataBufs.ev (8 * OpenFirst.dw a m0 72) ++ (OpenFirst.optB (OpenFirst.dw a m0 96) a.dataBufs.tb (tableBytes * OpenFirst.dw a m0 96) ++
      (OpenFirst.optB (if wordOf m0.dmem a.data 8 = 2 then 0 else OpenFirst.dw a m0 48) (BitVec.ofNat 64 (OpenFirst.dw a m0 56)) (8 * OpenFirst.dw a m0 48) ++ OpenFirst.optB (OpenFirst.dw a m0 120) a.dataBufs.nodes (32 * OpenFirst.dw a m0 120))))
    (Bm := OpenFirst.optB (if wordOf m0.dmem a.data 8 = 2 then wordOf m0.dmem a.stackVec 8 else 0) (if wordOf m0.dmem a.data 8 = 2 then a.stackBuf else 8#64) (8 * wordOf m0.dmem a.stackVec 8)) (comZ_of ht3 ?_) ?_
    (by simpa only [List.append_assoc] using d2) fun b hb ↦ ?_
  · have m1 := mk (k := 8 * OpenFirst.dw a m0 72) (wit (o := 912) (d := 72) (by decide)) (wit (o := 816) (d := 80) (by decide)) ((congrArg _ e72).trans (ofn _))
    have m2 := mk (k := tableBytes * OpenFirst.dw a m0 96) (wit (o := 896) (d := 96) (by decide)) (wit (o := 824) (d := 104) (by decide)) ((congrArg _ e96).trans (ofn _))
    have m3 := mk (k := 8 * OpenFirst.dw a m0 48) (wit (o := 592) (d := 48) (by decide)) (wit (o := 808) (d := 56) (by decide)) rfl
    have m4 := mk (k := 32 * OpenFirst.dw a m0 120) (wit (o := 904) (d := 120) (by decide)) (wit (o := 208) (d := 128) (by decide)) ((congrArg _ e120).trans (ofn _))
    rw [List.map_append, List.map_append, List.map_append, m1, m2, m4]
    split
    · rfl
    · rw [m3]
  · have hm := h.msg
    by_cases ht : wordOf m0.dmem a.data 8 = 2
    · rw [ite_eq_left ⟨rfl, ht⟩] at hm
      rw [ite_eq_left ht, ite_eq_left ht]
      exact mk hm.1 hm.2.1 (ofn _)
    · rw [ite_eq_right fun hx ↦ ht hx.2] at hm
      rw [ite_eq_right ht, ite_eq_right ht]
      exact mk hm.1 hm.2.1 rfl
  · have hb := d1 b (by simpa only [List.append_assoc] using hb)
    exact ⟨hob b hb, by rw [hop]; exact List.mem_map_of_mem hb⟩

/-- **The blocks of a later commitment**, in the order of the frees, with none of the stack's. -/
theorem opened_one (hi : i ≠ 0) (h : RecOpened a m0 own i level before n m) (hnames : (openedBufs a m0 i m).Nodup) (hheld : ∀ q ∈ openedBufs a m0 i m, ∃ n, (q, n) ∈ own) :
    ∃ (t1 t2 : Nat) (Bo Bz Bm : List (BitVec 64 × Nat)), FrWord m0 1680 t1 m ∧ FrWord m0 72 t2 m ∧ ComNames comL m0 t1 (Bo.map (·.1)) m ∧
      ComNames comZ m0 t2 (Bz.map (·.1)) m ∧ Bm.map (·.1) = frBuf m0 448 664 m ∧ (Bo ++ (Bz ++ Bm)).Nodup ∧ ∀ b ∈ Bo ++ (Bz ++ Bm), b ∈ own ∧ b.1 ∈ openedBufs a m0 i m := by
  have hop : openedBufs a m0 i m = laterBufs m0 1680 m := ite_eq_right hi
  have hh := h.held
  unfold OpenedHeld at hh
  rw [ite_eq_right hi] at hh
  obtain ⟨b, hcom⟩ := hh
  have htag : wordOf m.dmem (fr m0 1680) 8 < 2 := hcom.1.1
  have htagW : FrWord m0 1680 (wordOf m.dmem (fr m0 1680) 8) m := by
    obtain ⟨-, -, -, deep, maxG, -, -, -, -, hx⟩ := hcom.1.2.1
    unfold FrWord
    rcases hx with ⟨h0, -⟩ | ⟨h0, -⟩ | ⟨h0, -⟩ <;> exact (usize_word h0).symm ▸ ProverAsm.Bus.X64.wordAt_of_usizeAt h0
  have tag := h.tag
  rw [ite_eq_right hi] at tag
  have hm := h.msg
  rw [ite_eq_right fun hx ↦ hi hx.1] at hm
  have hpm : (frBuf m0 1752 1760 m ++ (frBuf m0 1776 1784 m ++ (frBuf m0 1728 1736 m ++ frBuf m0 1800 1808 m))).Perm (laterBufs m0 1680 m) := by
    unfold laterBufs
    rw [ite_eq_left htag]
    change List.Perm _ (frBuf m0 1728 1736 m ++ frBuf m0 1752 1760 m ++ frBuf m0 1776 1784 m ++ frBuf m0 1800 1808 m)
    exact List.perm_iff_count.mpr fun x ↦ by simp only [List.count_append]; omega
  rw [hop] at hnames hheld ⊢
  obtain ⟨Bo, e, ho⟩ := exists_blocks (own := own) (ps := frBuf m0 1752 1760 m ++ (frBuf m0 1776 1784 m ++ (frBuf m0 1728 1736 m ++ frBuf m0 1800 1808 m))) fun q hq ↦ hheld q (hpm.mem_iff.mp hq)
  refine ⟨_, _, Bo, [], [], htagW, tag, comL_of htag e, com_none _, ?_, ?_, fun b hb ↦ ?_⟩
  · unfold frBuf bufAt
    rw [hm.1.2]
    rfl
  · rw [List.append_nil, List.append_nil]
    exact List.Nodup.of_map _ (e ▸ hpm.nodup_iff.mpr hnames)
  · rw [List.append_nil, List.append_nil] at hb
    exact ⟨ho b hb, hpm.mem_iff.mp (e ▸ List.mem_map_of_mem hb)⟩

/-- **The blocks of the commitment that level `i` opens**, in the order of the frees. -/
theorem opened_lists (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hfx : RecFixed a m0 m) (hn : i = 0 → FrWord m0 1680 (2 ^ 64 - 1) m) (h : RecOpened a m0 own i level before n m)
    (hnames : (openedBufs a m0 i m).Nodup) (hheld : ∀ q ∈ openedBufs a m0 i m, ∃ n, (q, n) ∈ own) : ∃ (t1 t2 : Nat) (Bo Bz Bm : List (BitVec 64 × Nat)), FrWord m0 1680 t1 m ∧ FrWord m0 72 t2 m ∧ ComNames comL m0 t1 (Bo.map (·.1)) m ∧
      ComNames comZ m0 t2 (Bz.map (·.1)) m ∧ Bm.map (·.1) = frBuf m0 448 664 m ∧ (Bo ++ (Bz ++ Bm)).Nodup ∧ ∀ b ∈ Bo ++ (Bz ++ Bm), b ∈ own ∧ b.1 ∈ openedBufs a m0 i m := by
  by_cases hi : i = 0
  · subst hi
    exact opened_zero hE hfx (hn rfl) h
  · exact opened_one hi h hnames hheld

/-- **The blocks of a level whose tables are still there**, in the order of the return's frees, with the transcript's. `X`: the names of the cut's other buffers. -/
theorem base_parts (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hb : RecBase rt S σ T pool wp tb cell sc a m0 σ' own (openedBufs a m0 i m ++ X) i s m) (h : RecOpened a m0 own i level before n m) :
    ∃ (t1 t2 : Nat) (Bo Bz Bm Bw Br Bx : List (BitVec 64 × Nat)) (lines' : Nat → BitVec 64 × Nat) (sp : Sponge) (pb : PsBufs), Bx.map (·.1) = X ∧
      CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' (Bx ++ tailOwn Bo Bz Bm Bw Br pb.blocks) m ∧ Tail a m0 s.ps 1 t1 t2 Bo Bz Bm Bw Br pb.blocks m ∧ Holds s.ps.fs sp ∧
        ProverStateAt m.dmem a.ps sp s.ps.proof s.ps.openings pb ∧ ∀ b ∈ Bx ++ Bw, b ∈ own := by
  obtain ⟨lines', hk⟩ := hb.kept
  obtain ⟨sp, pb, q1, q2, q3, q4, q5⟩ := hb.transcript
  have hsub : (openedBufs a m0 i m).Sublist (levelBufs m0 m ++ (openedBufs a m0 i m ++ X) ++ pb.blocks.map (·.1)) := by
    rw [List.append_assoc, List.append_assoc]
    exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  obtain ⟨t1, t2, Bo, Bz, Bm, w1, w2, n1, n2, n3, n4, n5⟩ := opened_lists hE hb.fixed hb.none h (q4.sublist hsub) fun q hq ↦ q5 q (by simp [hq])
  obtain ⟨Bw, ew, ow⟩ := exists_blocks (own := own) (ps := frBuf m0 184 464 m ++ frBuf m0 496 504 m) fun q hq ↦ q5 q (List.mem_append_left _ (List.mem_append_left _ hq))
  obtain ⟨Br, er, or⟩ := exists_blocks (own := own) (ps := frBuf m0 688 696 m) fun q hq ↦ q5 q (List.mem_append_left _ (List.mem_append_right _ hq))
  obtain ⟨Bx, ex, ox⟩ := exists_blocks (own := own) (ps := X) fun q hq ↦ q5 q (by simp [hq])
  refine ⟨t1, t2, Bo, Bz, Bm, Bw, Br, Bx, lines', sp, pb, ex, ProverAsm.Whir.Rec.Rounds.kept_sub hk (fun b hb ↦ ?_) ?_, ⟨w1, w2, n1, n2, n3, .inl ⟨by decide, ew⟩, er, ⟨sp, pb, q1, q2, fun _ h ↦ h⟩⟩, q1, q2, fun b hb ↦ (List.mem_append.mp hb).elim (ox b) (ow b)⟩
  · simp only [tailOwn, List.mem_append] at hb
    rcases hb with hb | hb | hb | hb | hb | hb | hb
    exacts [ox b hb, (n5 b (by simp [hb])).1, (n5 b (by simp [hb])).1, (n5 b (by simp [hb])).1, ow b hb, or b hb, q3 b hb]
  · unfold levelBufs at q4
    rw [← ew, ← er, ← ex] at q4
    have q6 := List.nodup_append.mp q4
    have q7 := List.nodup_append.mp q6.1
    have q8 := List.nodup_append.mp q7.2.1
    have r1 : ((Bw ++ Br ++ Bx) ++ pb.blocks).Nodup := by
      refine List.Nodup.of_map (·.1) ?_
      rw [List.map_append, List.map_append, List.map_append]
      refine q4.sublist (List.Sublist.append_right ((List.Sublist.refl _).append (List.sublist_append_right _ _)) _)
    have r2 : ∀ b ∈ Bo ++ (Bz ++ Bm), ∀ c ∈ (Bw ++ Br ++ Bx) ++ pb.blocks, b ≠ c := fun b hb c hc he ↦ by
      obtain ⟨-, hb⟩ := n5 b hb
      rw [he] at hb
      rcases List.mem_append.mp hc with hc | hc
      · rcases List.mem_append.mp hc with hc | hc
        · exact q7.2.2 _ (by rw [← List.map_append]; exact List.mem_map_of_mem hc) _ (List.mem_append_left _ hb) rfl
        · exact q8.2.2 _ hb _ (List.mem_map_of_mem hc) rfl
      · exact q6.2.2 _ (List.mem_append_right _ (List.mem_append_left _ hb)) _ (List.mem_map_of_mem hc) rfl
    refine (List.Perm.nodup_iff ?_).mp (List.nodup_append.mpr ⟨n4, r1, r2⟩)
    exact List.perm_iff_count.mpr fun x ↦ by simp only [tailOwn, List.count_append]; omega

/-- **The blocks to free in a level whose tables are still there.** `X`: the names of the cut's other buffers. -/
theorem tail_of_base (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hb : RecBase rt S σ T pool wp tb cell sc a m0 σ' own (openedBufs a m0 i m ++ X) i s m) (h : RecOpened a m0 own i level before n m) :
    ∃ (t1 t2 : Nat) (Bo Bz Bm Bw Br K Bx : List (BitVec 64 × Nat)) (lines' : Nat → BitVec 64 × Nat), Bx.map (·.1) = X ∧ CallKept rt S σ T pool wp tb cell sc recFrame (a.owned ++ a.psBufs.blocks) a.ps m0 σ' lines' (Bx ++ tailOwn Bo Bz Bm Bw Br K) m ∧
      Tail a m0 s.ps 1 t1 t2 Bo Bz Bm Bw Br K m := by
  obtain ⟨t1, t2, Bo, Bz, Bm, Bw, Br, Bx, lines', _, pb, h1, h2, h3, -⟩ := base_parts hE hb h
  exact ⟨t1, t2, Bo, Bz, Bm, Bw, Br, pb.blocks, Bx, lines', h1, h2, h3⟩

end

#guard_axioms opened_lists
#guard_axioms base_parts
#guard_axioms tail_of_base

end

end ProverAsm.Whir.Rec.Return
