module

public import ProverAsm.Bus.X64.Products.Round.Step
import ProverAsm.Bus.X64.Products.Round.LeaveWalks
import all ProverAsm.Bus.X64.Products.Round.LeaveWalks
public import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Bus.X64.Products.Kit.Walk
import ProverAsm.Bus.X64.Products.Kit.Stops
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Kit.Transcript
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Heavy

/-!
# The groups are left

`leave`: from the next message's weights (6251), below 1024 rows, to the head of the scalar loop (6371): `leave_groups` for each of the three trees. Its one other end is a refused allocation inside `leave_groups`.
-/

namespace ProverAsm.Bus.X64.Products.Round

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement.Bus.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame
open LeanVM.Semantics LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- The blocks of a round besides those of the tree `t`, with `more`. -/
def restBlocks (g : ProductsArgs) (B : Bufs) (P R : Buf) (L : Fin 3 → TreeBufs) (t : Fin 3) (more : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) :=
  B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun s ↦ if s = t then [] else (L s).blocks) ++ more)

end

section

/-- **The blocks of a round with `X` in the place of the buffers of the tree `t`.** -/
theorem trees_perm {g : ProductsArgs} {B : Bufs} {P R : Buf} {L : Fin 3 → TreeBufs} (t : Fin 3) (X : TreeBufs) (more : List (BitVec 64 × Nat)) :
    (B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun s ↦ (Function.update L t X s).blocks) ++ more)).Perm (X.blocks ++ restBlocks g B P R L t more) := by
  have hf : List.finRange 3 = [0, 1, 2] := by decide
  rw [List.perm_iff_count]
  intro a
  unfold restBlocks
  simp only [hf, List.flatMap_cons, List.flatMap_nil, List.count_append, List.append_nil]
  fin_cases t <;> simp [Function.update] <;> omega

/-- The tree's table is the same. -/
theorem treeOk_leave {st : Layer} {T : Array E} {i : Nat} (h : ProverAsm.Model.Gkr.TreeOk st T i) : ProverAsm.Model.Gkr.TreeOk (ProverAsm.Model.Gkr.LayerState.leaveGroups st) T i := by
  rw [ProverAsm.Model.Gkr.leaveGroups_eq]
  exact ⟨h.rep, h.sorted, h.rows, h.table⟩

/-- **A tree's state without its groups**: the buffers `b'` hold it, with the runs' buffer as it was. -/
theorem treeState_left {d d' : DataMem} {a : BitVec 64} {b : TreeBufs} {b' : LayerBufs} {st : Layer} {T : Array E} {i : Nat} (h : TreeStateAt d a b st T i)
    (hl : LayerAt d' a b'.vp b'.vcap (ProverAsm.Model.Gkr.LayerState.leaveGroups st)) (hb : b'.At d' a)
    (hc : b' = b.toLayerBufs ∧ (∀ i < 104, d'.get? (off a i) = d.get? (off a i)) ∨ b'.gcap = 0 ∧ b'.scap = 0 ∧ b'.gp = 64 ∧ b'.sp = 64 ∧ UsizeAt d' (off a 64) 0 ∧
      ∀ i < 104, 72 ≤ i → d'.get? (off a i) = d.get? (off a i)) : TreeStateAt d' a ⟨b', b.ocap⟩ (ProverAsm.Model.Gkr.LayerState.leaveGroups st) T i := by
  have e := ProverAsm.Model.Gkr.leaveGroups_fields st
  have hg : (ProverAsm.Model.Gkr.LayerState.leaveGroups st).groups.size = 0 := by rw [e.2.2.1]; rfl
  have h72 : ∀ i < 104, 72 ≤ i → d'.get? (off a i) = d.get? (off a i) := hc.elim (fun hc i hi _ ↦ hc.2 i hi) fun hc ↦ hc.2.2.2.2.2
  have word : ∀ {o n : Nat}, o + 8 ≤ 104 → (∀ i < 104, o ≤ i → d'.get? (off a i) = d.get? (off a i)) → UsizeAt d (off a o) n → UsizeAt d' (off a o) n := fun {o n} ho hs hu ↦ Ag.usize hu fun i hi ↦ by
    have := hs (o + i) (by omega) (by omega)
    simpa only [off, BitVec.ofNat_add, BitVec.add_assoc] using this
  refine ⟨hl, hb, ⟨word (by omega) h72 h.onesCap.1, by rw [e.2.2.2]; exact h.onesCap.2⟩, ⟨by omega, ?_⟩, ?_, treeOk_leave h.ok, fun i hi ↦ by omega, ?_, by rw [e.2.2.2, e.2.1]; exact h.ends⟩
  · rcases hc with ⟨rfl, -⟩ | ⟨h1, -, h3, -⟩
    · exact h.groups.2
    · rw [h1, h3]; decide
  · rcases hc with ⟨rfl, hs⟩ | ⟨-, h2, -, h4, h5, -⟩
    · obtain ⟨n, h1, h2⟩ := h.spare
      exact ⟨n, word (by omega) (fun i hi _ ↦ hs i hi) h1, h2⟩
    · exact ⟨0, h5, Nat.zero_le _, by rw [h2, h4]; decide⟩
  · have := h.stored
    rw [ProverAsm.Model.Gkr.leaveGroups_eq]
    exact this

/-- The ranges that the call for the tree `t` changes. -/
theorem tree_clear : ∀ t : Fin 3, clear (frOf [(0, 0, 8)]) (1808 + 104 * t.val) 104 = true := by decide

theorem tree_other : ∀ s t : Fin 3, s ≠ t → clear (frOf [(0, 0, 8)] ++ [(1808 + 104 * t.val, 1808 + 104 * t.val + 104)]) (1808 + 104 * s.val) 104 = true := by decide

theorem tree_mono : ∀ t : Fin 3, ((frOf [(0, 0, 8)] ++ [(1808 + 104 * t.val, 1808 + 104 * t.val + 104)]).all fun r ↦ Nat.ble r.2 r.1 || [(0, 0), (1808, 2120)].any fun r' ↦ Nat.ble r'.1 r.1 && Nat.ble r.2 r'.2) = true := by
  decide

/-- The one constant of `leave_groups`. -/
theorem one_regions [Kraken.Labels] : tableRegions leaveGroupsRodata = [((Kraken.label! oneLabel).toBitVec, 24)] := by
  show [(_, (wordsLE [1, 0, 0]).length)] = _
  rw [show (wordsLE [1, 0, 0]).length = 24 by decide]

theorem leave_called : (calls.any fun c ↦ c.2 == some leaveGroupsLabel) = true := by decide +kernel

theorem leave_plain : leaveGroupsLabel ∉ stopEntries ∧ '@' ∉ leaveGroupsLabel.toList := by decide +kernel

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {rw' : List (BitVec 64 × Nat)}
  {lines : Nat → BitVec 64 × Nat} {k : Nat} {s0 st : MachineState} {Q : MachineState → Prop} {j r : Nat} {x y : RoundState} {c : E} {sp : Sponge} {bytes : List UInt8} {B : Bufs} {P R : Buf}
  {L : Fin 3 → TreeBufs} {ls : Fin 3 → Layer} {more own rest : List (BitVec 64 × Nat)}

/-- **What `leave_groups` asks of the regions** of the tree at the word `o` of the frame. -/
theorem leave_regions (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hSr : Sr + 3184 ≤ S)
    (Rc : RoAt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' m0 (tableRegions leaveGroupsRodata)) (hG : ∀ r ∈ tableRegions leaveGroupsRodata, GotApart r.1 r.2) {m : MachineData}
    (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) (g.taken ++ g.ps.proofBlock) (g.regions m0) m0 σ' lines own m) {X : TreeBufs} {st : Layer} (hp : own.Perm (X.blocks ++ rest))
    (hn : st.ones.length ≤ X.ocap) {o : Nat} (ho : o + 104 ≤ 3072) :
    Regions σ' m Sr (tableRegions leaveGroupsRodata ++ (gf m0 o, 104) :: (X.toLayerBufs.onesRegion st ++ X.toLayerBufs.blocks)) := by
  have h1 := H.depth
  have hnd := List.nodup_append.mp (hp.nodup_iff.mp (own_nodup h))
  have hnd' := List.nodup_append.mp hnd.1
  have inb : ∀ b ∈ X.toLayerBufs.blocks, b ∈ own := fun b hb ↦ hp.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hb))
  -- The runs' bytes are in their buffer.
  have hones : ∀ b ∈ X.toLayerBufs.onesRegion st, ∃ b' ∈ own, b' ∉ X.toLayerBufs.blocks ∧ 0 < b.2 ∧ NoWrap b.1 b.2 ∧ ∀ q, InRange b.1 b.2 q → InRange b'.1 b'.2 q := fun b hb ↦ by
    obtain ⟨hb, h0⟩ := List.mem_filter.mp hb
    obtain rfl := List.mem_singleton.mp hb
    have h0 : 0 < 16 * st.ones.length := of_decide_eq_true h0
    have hm : (X.op, 16 * X.ocap) ∈ (Buf.mk X.op X.ocap).block 16 := by rw [Buf.block, ite_eq_right (by simp only; omega)]; exact List.mem_singleton_self _
    have ho := hp.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ hm))
    have hw := (own_live h ho).2.1
    exact ⟨_, ho, fun hx ↦ hnd'.2.2 _ hx _ hm rfl, h0, by unfold NoWrap at hw ⊢; simp only at hw ⊢; omega, fun q hq ↦ Nat.lt_of_lt_of_le hq (by simp only; omega)⟩
  have offs : ∀ b ∈ own, ∀ q, InRange b.1 b.2 q → Mine S rw' own m0 q ∧ ¬ scratchRet m Sr q := fun b hb q hq ↦ ⟨.inr (.inr ⟨b, hb, hq⟩), fun hx ↦ h.own_stk H hb hq (callee_off H h hSr hx)⟩
  have frm : ∀ q, InRange (gf m0 o) 104 q → Mine S rw' own m0 q ∧ ¬ scratchRet m Sr q := fun q hq ↦ by
    obtain ⟨i, hi, rfl, -⟩ := gf_in hq ho
    have h3 := H.rsp
    have h4 := H.room
    have h5 := H.gf_nat (o := i) (by omega)
    exact ⟨.inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩, gf_ret H h.rsp hSr hi⟩
  have hL : Lent S Sr rw' own m0 m ((gf m0 o, 104) :: (X.toLayerBufs.onesRegion st ++ X.toLayerBufs.blocks)) := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨gf_wrap H ho, frm⟩
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨b', h6, -, -, h7, h8⟩ := hones r hr
      exact ⟨h7, fun q hq ↦ offs b' h6 q (h8 q hq)⟩
    · exact ⟨(own_live h (inb r hr)).2.1, offs r (inb r hr)⟩
  have hpos : ∀ r ∈ (gf m0 o, 104) :: (X.toLayerBufs.onesRegion st ++ X.toLayerBufs.blocks), 0 < r.2 := fun r hr ↦ by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact Nat.succ_pos _
    rcases List.mem_append.mp hr with hr | hr
    · exact (hones r hr).choose_spec.2.2.1
    · exact (own_live h (inb r hr)).2.2.2.2.1
  have hpw : ((gf m0 o, 104) :: (X.toLayerBufs.onesRegion st ++ X.toLayerBufs.blocks)).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
    refine List.pairwise_cons.mpr ⟨fun r hr ↦ Fragment.apart_of_disjoint (Nat.succ_pos _) (hpos r (List.mem_cons_of_mem _ hr)) (gf_wrap H ho) (hL r (List.mem_cons_of_mem _ hr)).1 fun q h6 h7 ↦ ?_,
      List.pairwise_append.mpr ⟨?_, hnd'.1.imp_of_mem fun hb hb' hne ↦ own_apart h (inb _ hb) (inb _ hb') hne, fun r hr r' hr' ↦ ?_⟩⟩
    · obtain ⟨i, hi, rfl, -⟩ := gf_in h6 ho
      rcases List.mem_append.mp hr with hr | hr
      · obtain ⟨b', h8, -, -, -, h9⟩ := hones r hr
        exact h.own_stk H h8 (h9 _ h7) (gf_slot H hi)
      · exact h.own_stk H (inb r hr) h7 (gf_slot H hi)
    · unfold LayerBufs.onesRegion
      exact (List.pairwise_singleton _ _).filter _
    · obtain ⟨b', h8, h9, h10, h11, h12⟩ := hones r hr
      exact Fragment.apart_of_disjoint h10 (own_live h (inb r' hr')).2.2.2.2.1 h11 (own_live h (inb r' hr')).2.1 fun q h13 h14 ↦ h9 (own_eq h h8 (inb r' hr') (h12 q h13) h14 ▸ hr')
  have hreg := hL.regions H h (by have := H.room; omega) (by omega) (by omega) (fun r hr h0 ↦ absurd (hpos r hr) (by omega)) hpw
  refine ⟨fun r hr ↦ (List.mem_append.mp hr).elim (fun hr ↦ ⟨Rc.offStack H h (by omega) (by omega) hr, fun i hi ↦ (Rc.now H h ⟨r, hr, inRange_lt' hi⟩).2.2.1, hG r hr⟩) (hreg.1 r), ?_⟩
  refine List.pairwise_append.mpr ⟨by rw [one_regions]; exact List.pairwise_singleton _ _, hreg.2, fun t ht r hr ↦ ?_⟩
  refine Fragment.apart_of_disjoint ?_ (hpos r hr) (Rc.off t ht).1 (hL r hr).1 fun _ hq hq' ↦ hL.ro H h Rc ⟨r, hr, hq'⟩ ⟨t, ht, hq⟩
  rw [one_regions] at ht
  obtain rfl := List.mem_singleton.mp ht
  exact Nat.succ_pos _

/-- **The groups of one tree are left.** -/
theorem leave_tree (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hr : ∀ b ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, b ∈ rw')
    (hl : ∀ b ∈ psRest g, b ∈ σ.live) (hp : Placed productsCode k) (hspec : LeaveGroupsSpec rt Sr) (hSr : Sr + 3184 ≤ S)
    (Rc : RoAt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' m0 (tableRegions leaveGroupsRodata)) (hT : TablesAt m0 S leaveGroupsRodata)
    (hG : ∀ r ∈ tableRegions leaveGroupsRodata, GotApart r.1 r.2) {i ret o n : Nat} {t : Fin 3} {xs : List (Reg64 × Sym)} {kr : List Reg64} (ho : o = 1808 + 104 * t.val)
    (h : InRound rt S σ T pool wp tb cell sc g m0 j r n x y c sp bytes more σ' lines B P R L ls st.data) {S1 : SState}
    (hw : run productsCode Leave.jt [] (Leave.cut i ret [] xs).i (Leave.cut i ret [] xs).S = some [⟨[], S1, .call leaveGroupsLabel ret⟩])
    (h1 : S1.reg .rsp = some (.ptr 0 (0 : Nat)) ∧ S1.reg .rbp = some (.var 18) ∧ S1.reg .r13 = some (.var 19) ∧ S1.reg .rdi = some (.ptr 0 ((o + 8 : Nat) : Int)) ∧ writesWithin S1 [(0, 0, 8)] = true)
    (hxs : ∀ p ∈ xs, reg st.data p.1 = p.2.eval ((Leave.cut i ret [] xs).envAt k (ghosts m0 [reg st.data .rbp, reg st.data .r13]) st.data)) (hkr : ∀ r ∈ kr, calleeSaved r = true ∧ S1.reg r = some (.reg r))
    (hpc : st.pc = Host.addrOf (k + i)) (hs : Reaches s0 st)
    (cont : ∀ st' σ'' L' ls', st'.pc = Host.addrOf (k + ret) → InRound rt S σ T pool wp tb cell sc g m0 j r n x y c sp bytes more σ'' lines B P R L' ls' st'.data →
      reg st'.data .r13 = reg st.data .r13 → (∀ r ∈ kr, reg st'.data r = reg st.data r) → (ls' t).groups = #[] → (∀ s, s ≠ t → ls' s = ls s) → FrSame m0 [(0, 0), (1808, 2120)] st.data.dmem st'.data.dmem → OwnSame more st.data.dmem st'.data.dmem →
      Reaches s0 st' → Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k s0 st) st') : Eventually (step1 Host.exe) (fun st ↦ Q st ∨ ProductsRefused k s0 st) st := by
  have hk := (kept_body H).mp h.walking.kept
  have hdp := H.depth
  have htl := t.isLt
  have hrs : (Leave.cut i ret [] xs).regions (ghosts m0 [reg st.data .rbp, reg st.data .r13]) = frameReg m0 :: [] := rfl
  refine tmpl_walk H hk hp hw hrs (fun _ hr ↦ by cases hr) .nil hpc (fun p hp' ↦ ?_) (fun w hw' ↦ by cases hw') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp')
    ⟨rfl, trivial⟩ hs ⟨fun st1 hl1 hs1 ↦ ?_, trivial⟩
  · rcases List.mem_append.mp hp' with hp' | hp'
    swap
    · exact hxs p hp'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact h.walking.kept.rsp.trans (frame_ptr H hrs 0).symm
    · rfl
    · rfl
  obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H hk hrs (fun _ hr ↦ by cases hr) .nil hl1 h1.1 (f' := depth m0 + 8) (by omega) h1.2.2.2.2 (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact .inl ⟨rfl, by decide⟩)
  have hq : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hq1 q hq fun p hp' hne ↦ absurd (by rw [List.mem_singleton.mp hp']) hne
  have e : reg st1.data .rdi = gf m0 o := (tmpl_reg hl1 h1.2.2.2.1).trans (frame_ptr H hrs o)
  -- The blocks, those of the tree first.
  have hup : Function.update L t (L t) = L := Function.update_eq_self t L
  have hperm := trees_perm (g := g) (B := B) (P := P) (R := R) (L := L) t (L t) more
  rw [hup] at hperm
  generalize hown : B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun s ↦ (L s).blocks) ++ more) = own at hperm hk hk1
  have hrest : ∀ b ∈ restBlocks g B P R L t more, b ∈ own := fun b hb ↦ hperm.mem_iff.mpr (List.mem_append_right _ hb)
  have hosame : OwnSame own st.data.dmem st1.data.dmem := fun b hb q hq' ↦ hq q (hk.own_stk H hb hq')
  have hT1 := (h.trees t).keep (d' := st1.data.dmem) (own := own) (hf1.ag (tree_clear t) (by omega)) hosame fun _ hx ↦ hperm.mem_iff.mpr (List.mem_append_left _ hx)
  rw [← ho] at hT1
  have inb : ∀ b ∈ (L t).toLayerBufs.blocks, b ∈ own := fun b hb ↦ hperm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_left _ hb))
  refine callee_step H (l := leaveGroupsLabel) (E := fun st' ↦ AtStop st' ∧ AllocStop st') (Q := LeaveGroupsPost rt Sr σ' (ls t) (L t).toLayerBufs st1.data) hSr hk1 hl1.2.2.1 (fun hrt hcr ↦ ?_) hs1
    (fun st' h2 h3 ↦ .done _ (.inr (sub_stop leave_called leave_plain hs1 hl1.2.2.1 h2 (.of_stop h3.2)))) fun m' hpost ↦ ?_
  · have := hspec σ' (ls t) (L t).toLayerBufs st1.data ⟨hrt, hcr, by rw [e]; exact hT1.layer, by rw [e]; exact hT1.bufs, fun i hi ↦ ?_, fun x hx ↦ hk1.own.live x (inb x hx), ?_,
      Rc.tablesAt H hk1 (by omega) (by omega) hT, by rw [e]; exact leave_regions H hSr Rc hG hk1 hperm hT1.onesCap.2 (by omega), hT1.ok.sorted, hT1.nones⟩
    · rwa [← hl1.2.2.1] at this
    · rw [e, ← gf_add]
      exact hk1.stk_map H (gf_slot H (by omega))
    · have := hT1.groups.1
      have := hT1.groups.2.1
      omega
  obtain ⟨σ'', b', hrel, hdf, hh, l1, l2, l3, hno, hlay, hbufs, hop, hcase⟩ := hpost
  rw [e] at hrel hno hlay hbufs hcase
  let X : TreeBufs := ⟨b', (L t).ocap⟩
  have hXb : X.blocks = b'.blocks ++ (Buf.mk (L t).op (L t).ocap).block 16 := by show b'.blocks ++ (Buf.mk b'.op _).block 16 = _; rw [hop]
  have hT2 : TreeStateAt m'.dmem (gf m0 o) X (ProverAsm.Model.Gkr.LayerState.leaveGroups (ls t)) _ _ := treeState_left hT1 hlay hbufs (hcase.imp_right fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
  set O := (Buf.mk (L t).op (L t).ocap).block 16 with hO
  have hpermO : own.Perm ((L t).toLayerBufs.blocks ++ (O ++ restBlocks g B P R L t more)) := by rw [← List.append_assoc]; exact hperm
  have hperm' := (trees_perm (g := g) (B := B) (P := P) (R := R) (L := L) t X more).trans (.of_eq (show _ = b'.blocks ++ (O ++ restBlocks g B P R L t more) by rw [hXb, List.append_assoc]))
  have hnd := List.nodup_append.mp (hpermO.nodup_iff.mp (own_nodup hk1))
  have inkp : ∀ b ∈ O ++ restBlocks g B P R L t more, b ∈ own ∧ b ∉ (L t).toLayerBufs.blocks := fun b hb ↦ ⟨hpermO.mem_iff.mpr (List.mem_append_right _ hb), fun hx ↦ hnd.2.2 b hx b hb rfl⟩
  -- The blocks of the new state: the old ones, or one that was none of the frame's.
  have hnew : ∀ b ∈ b'.blocks, ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (st1.data.dmem.get? q).isNone ∨ InRegions (L t).toLayerBufs.blocks q := fun b hb q hq' ↦ by
    rcases hcase with ⟨rfl, -⟩ | ⟨c1, c2, -, -, -, -, hfr⟩
    · exact .inr (.inr ⟨b, hb, hq'⟩)
    · obtain rfl : b = (b'.vp, 24 * b'.vcap) := by
        obtain ⟨hb, h0⟩ := List.mem_filter.mp hb
        have h0 := of_decide_eq_true h0
        simp only [c1, c2, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · rfl
        · exact absurd h0 (by simp)
        · exact absurd h0 (by simp)
      have := (hfr.1.2.2 _ hq').1
      rw [eq_add_off] at this
      exact this.imp_right fun hx ↦ .inl (hx.resolve_right id)
  have hndn : (B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun s ↦ (Function.update L t X s).blocks) ++ more)).Nodup := by
    rcases hcase with ⟨rfl, -⟩ | ⟨c1, c2, -⟩
    · exact hperm'.nodup_iff.mpr (hpermO.nodup_iff.mp (own_nodup hk1))
    · refine hperm'.nodup_iff.mpr (List.nodup_append.mpr ⟨?_, hnd.2.1, fun a ha b hb he ↦ ?_⟩)
      · unfold LayerBufs.blocks
        rw [c1, c2]
        by_cases h0 : 0 < 24 * b'.vcap <;> simp [h0]
      · subst he
        obtain ⟨h3, h4⟩ := inkp a hb
        have h5 := inRange_self (a := a.1) (own_live hk1 h3).2.2.2.2.1
        have h6 := live_byte hk1.la (hk1.own.live a h3) h5
        rcases hnew a ha _ h5 with h7 | h7 | ⟨b2, h7, h8⟩
        · exact h6.2 h7
        · exact not_none_of_some h6.1 h7
        · exact h4 (own_eq hk1 h3 (inb b2 h7) h5 h8 ▸ h7)
  refine ⟨σ'', _, _, fun _ ↦ False, (L t).toLayerBufs.blocks, b'.blocks ++ (L t).toLayerBufs.blocks.filter (· ∈ σ''.live), _, O ++ restBlocks g B P R L t more, [(o, o + 104)], hrel, hh, hdf, fun b ↦ ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩,
    inb, inkp, fun q hq' ↦ ?_, fun q hq' ho' ↦ ?_, fun q hq' ↦ hq', fun b hb q hq' ↦ ?_, fun b hb ↦ ?_, hndn, fun st2 est hk2 ha hsm ↦ ?_⟩
  · by_cases hx : b ∈ (L t).toLayerBufs.blocks
    · exact .inr (List.mem_append_right _ (List.mem_filter.mpr ⟨hx, decide_eq_true hb⟩))
    · exact (l2 b hb).imp (fun h ↦ ⟨h, hx⟩) (List.mem_append_left _)
  · rcases hb with hb | hb
    · exact l1 b hb.1 hb.2
    · exact (List.mem_append.mp hb).elim (l3 b) fun hb ↦ of_decide_eq_true (List.mem_filter.mp hb).2
  · obtain ⟨b, hb, hin⟩ := hq'
    rcases List.mem_cons.mp hb with rfl | hb
    · obtain ⟨i, hi, e1, h2, h3⟩ := gf_in hin (by omega)
      exact .inr (.inl ⟨i, hi, e1, _, List.mem_singleton_self _, h2, h3⟩)
    · exact .inl ⟨b, hb, hin⟩
  · obtain ⟨b, hb, hin⟩ := hq'
    rcases List.mem_cons.mp hb with rfl | hb
    · exact absurd ho' (hno q ⟨_, List.mem_singleton_self _, hin⟩)
    · exact ⟨b, hb, hin⟩
  · exact (List.mem_append.mp hb).elim (fun hb ↦ hnew b hb q hq') fun hb ↦ .inr (.inr ⟨b, (List.mem_filter.mp hb).1, hq'⟩)
  · rcases List.mem_append.mp (hperm'.mem_iff.mp hb) with hb | hb
    · exact .inr (List.mem_append_left _ hb)
    · exact .inl (inkp b hb)
  subst est
  have hff : FrSame m0 [(0, 0), (1808, 2120)] st.data.dmem st2.data.dmem := (hf1.trans ha.frame).mono (by rw [ho]; exact tree_mono t)
  have hkp : OwnSame (O ++ restBlocks g B P R L t more) st.data.dmem st2.data.dmem := (hosame.sub fun b hb ↦ (inkp b hb).1).trans ha.blocks
  refine cont st2 σ'' (Function.update L t X) (Function.update ls t (ProverAsm.Model.Gkr.LayerState.leaveGroups (ls t))) (ha.pc.trans hl1.2.2.2)
    (h.stepTrees (n' := n) H hr hl ((kept_body H).mpr hk2) ((ha.regs .rbp rfl).trans (tmpl_reg hl1 h1.2.1)) hff (by decide +kernel) (hkp.sub fun b hb ↦ ?_)
      (fun q hq' ↦ (ha.written q hq' id).trans (hq q fun hx ↦ H.stk_blocks hx (inl_reg hq'))) fun s ↦ ?_)
    ((ha.regs .r13 rfl).trans (tmpl_reg hl1 h1.2.2.1)) (fun r hr ↦ (ha.regs r (hkr r hr).1).trans (tmpl_reg hl1 (hkr r hr).2)) (by rw [Function.update_self]; exact (ProverAsm.Model.Gkr.leaveGroups_fields _).2.2.1) (fun s hs ↦ Function.update_of_ne hs _ _) hff
    (hkp.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hb))) ha.reach
  · rcases List.mem_append.mp hb with hb | hb
    · exact List.mem_append_right _ (List.mem_append_left _ hb)
    · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_left _ hb)))
  · by_cases hst : s = t
    · subst hst
      rw [Function.update_self, Function.update_self, ← ho]
      exact hT2
    · rw [Function.update_of_ne hst, Function.update_of_ne hst]
      refine (h.trees s).keep ((hf1.trans ha.frame).ag ?_ (by have := s.isLt; omega)) hkp fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_append_right _ ?_)))
      · rw [ho]; exact tree_other s t hst
      · exact List.mem_flatMap.mpr ⟨s, List.mem_finRange s, by rw [ite_eq_right hst]; exact hb⟩

/-- **The groups are left and the scalar loop starts** (`RoundParts.leave`). -/
public theorem leave (H : Home rt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' (g.regions m0) m0) (hr : ∀ b ∈ (reg m0 .rdx, TranscriptTier.psSize) :: psRest g, b ∈ rw')
    (hl : ∀ b ∈ psRest g, b ∈ σ.live) (hp : Placed productsCode k) (hspec : LeaveGroupsSpec rt Sr) (hSr : Sr + 3184 ≤ S)
    (Rc : RoAt S σ T pool wp tb cell sc (g.taken ++ g.ps.proofBlock) rw' m0 (tableRegions leaveGroupsRodata)) (hT : TablesAt m0 S leaveGroupsRodata)
    (hG : ∀ r ∈ tableRegions leaveGroupsRodata, GotApart r.1 r.2) (hlt : 2 ^ (g.D - leftAt g.D j - r) < 1024) :
    Part k 6251 (WeightsHere rt S σ T pool wp tb cell sc g m0 j r) (At k 6371 (ScalarAt rt S σ T pool wp tb cell sc g m0 j r 0)) := by
  rintro m ⟨x, y, c, sp, bytes, σ1, lines, B, P, R, L, W, ls, h⟩
  have h0 := h.round
  have hk := (kept_body H).mp h0.walking.kept
  have hdp := H.depth
  have hrows : FW m0 m 1904 (ls 0).logicalRows := by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt (h0.trees 0).layer.2.2.2.2
    rwa [show off (gf m0 (1808 + 104 * (0 : Fin 3).val)) 96 = gf m0 1904 from (gf_add m0 1808 96).symm] at this
  have hn : (ls 0).logicalRows < 1024 := by rw [(h0.trees 0).ok.rows]; exact hlt
  have hrs : (Leave.cut 6251 0 Leave.rowsW).regions (ghosts m0 [reg m .rbp, reg m .r13, BitVec.ofNat 64 (ls 0).logicalRows]) = frameReg m0 :: [] := rfl
  refine tmpl_walk H hk (st := ⟨m, _⟩) hp Leave.wTest hrs (fun _ hr ↦ by cases hr) .nil rfl (fun p hp' ↦ ?_) (fun w hw' ↦ ?_) (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp')
    (fun _ hp' ↦ by cases hp') ⟨trivial, trivial, trivial⟩ (.refl _) ⟨fun st1 hl1 hs1 ↦ ?_, fun st1 hl1 _ ↦ ?_, trivial⟩
  · simp only [Leave.cut, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact h0.walking.kept.rsp.trans (frame_ptr H hrs 0).symm
    · rfl
    · rfl
  · obtain rfl := List.mem_singleton.mp hw'
    exact frame_in H hrs (ByteWord.ofNat hrows)
  swap
  · exfalso
    have e : (CmpOp.ult.apply .W64 (BitVec.ofNat 64 (ls 0).logicalRows) (BitVec.ofNat 64 1023) || CmpOp.eq.apply .W64 (BitVec.ofNat 64 (ls 0).logicalRows) (BitVec.ofNat 64 1023)) = false := hl1.2.1.1
    obtain ⟨e1, e2⟩ := Bool.or_eq_false_iff.mp e
    have e1 := of_decide_eq_false (cmp_ult (by omega) (by decide) e1).symm
    have e2 := of_decide_eq_false (cmp_eq (by omega) (by decide) e2).symm
    omega
  obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H hk hrs (fun _ hr ↦ by cases hr) .nil hl1 (show Leave.wTest.S0.reg .rsp = some (.ptr 0 (8 : Nat)) by decide +kernel) (f' := depth m0) (by omega) (lim := []) (by decide +kernel)
    (fun _ hp' ↦ by cases hp')
  have hq : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = m.dmem.get? q := fun q hq ↦ hq1 q hq fun _ hp' ↦ by cases hp'
  have core : ∀ b ∈ roundBlocks g B P R L, b ∈ B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L t).blocks) ++ W.blocks) := fun b hb ↦
    (List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)
  have h1 := h0.step H hr hl ((kept_body H).mpr hk1) (tmpl_reg hl1 (show Leave.wTest.S0.reg .rbp = some (.var 18) by decide +kernel)) hf1 (by decide +kernel) (fun b hb' q hq' ↦ hq q (hk.own_stk H (core b hb') hq'))
    fun q hq' ↦ hq q fun hx ↦ H.stk_blocks hx (inl_reg hq')
  have o1 : OwnSame W.blocks m.dmem st1.data.dmem := fun b hb q hq' ↦ hq q (hk.own_stk H (List.mem_append_right _ (List.mem_append_right _ hb)) hq')
  have r1 : reg st1.data .r13 = reg m .r13 := tmpl_reg hl1 (show Leave.wTest.S0.reg .r13 = some (.var 19) by decide +kernel)
  refine leave_tree H hr hl hp hspec hSr Rc hT hG (o := 1808) (t := 0) rfl h1 Leave.wCall0 ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (kr := []) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) hl1.2.2 hs1
    fun st2 σ2 L2 ls2 p2 h2 r2 _ g2 e2 f2 o2 s2 ↦ ?_
  refine leave_tree H hr hl hp hspec hSr Rc hT hG (o := 1912) (t := 1) rfl h2 Leave.wCall1 ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (kr := []) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) p2 s2
    fun st3 σ3 L3 ls3 p3 h3 r3 _ g3 e3 f3 o3 s3 ↦ ?_
  refine leave_tree H hr hl hp hspec hSr Rc hT hG (o := 2016) (t := 2) rfl h3 Leave.wCall2 ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩ (kr := []) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) p3 s3
    fun st4 σ4 L4 ls4 p4 h4 r4 _ g4 e4 f4 o4 s4 ↦ ?_
  have hk4 := (kept_body H).mp h4.walking.kept
  have hrs4 : (Leave.cut 6363 0 []).regions (ghosts m0 [reg st4.data .rbp, reg st4.data .r13]) = frameReg m0 :: [] := rfl
  refine tmpl_walk H hk4 hp Leave.wEnd hrs4 (fun _ hr ↦ by cases hr) .nil p4 (fun p hp' ↦ ?_) (fun w hw' ↦ by cases hw') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp') (fun _ hp' ↦ by cases hp')
    (fun _ hp' ↦ by cases hp') ⟨trivial, trivial⟩ s4 ⟨fun st5 hl5 _ ↦ ?_, trivial⟩
  · simp only [Leave.cut, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact h4.walking.kept.rsp.trans (frame_ptr H hrs4 0).symm
    · rfl
    · rfl
  obtain ⟨hk5, hf5, hq5⟩ := tmpl_leaf H hk4 hrs4 (fun _ hr ↦ by cases hr) .nil hl5 (show Leave.wEnd.S0.reg .rsp = some (.ptr 0 (8 : Nat)) by decide +kernel) (f' := depth m0) (by omega) (lim := [(0, 656, 680)])
    (by decide +kernel) (fun p hp' ↦ by rw [List.mem_singleton.mp hp']; exact .inl ⟨rfl, by decide⟩)
  have hq' : ∀ q, ¬ scratchRet m0 S q → st5.data.dmem.get? q = st4.data.dmem.get? q := fun q hq ↦ hq5 q hq fun p hp' hne ↦ absurd (by rw [List.mem_singleton.mp hp']) hne
  have core' : ∀ b ∈ roundBlocks g B P R L4, b ∈ B.blocks g ++ (P.block 24 ++ R.block 24 ++ ((List.finRange 3).flatMap fun t ↦ (L4 t).blocks) ++ W.blocks) := fun b hb ↦
    (List.mem_append.mp hb).elim (List.mem_append_left _) fun hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)
  have h5 := h4.step H hr hl ((kept_body H).mpr hk5) (tmpl_reg hl5 (show Leave.wEnd.S0.reg .rbp = some (.var 18) by decide +kernel)) hf5 (by decide +kernel) (fun b hb' q hq ↦ hq' q (hk4.own_stk H (core' b hb') hq))
    fun q hq ↦ hq' q fun hx ↦ H.stk_blocks hx (inl_reg hq)
  have o5 : OwnSame W.blocks st4.data.dmem st5.data.dmem := fun b hb q hq ↦ hq' q (hk4.own_stk H (List.mem_append_right _ (List.mem_append_right _ hb)) hq)
  have ff := (((hf1.trans f2).trans f3).trans f4).trans hf5
  refine .done _ (.inl ⟨hl5.2.2, x, y, c, sp, bytes, σ4, lines, B, P, R, L4, W, ls4, h5, h.more, h.weights.keep (ff.ag (by decide +kernel) (by decide)) ((((o1.trans o2).trans o3).trans o4).trans o5) (fun _ h ↦ h),
    by decide, hlt, fun t ↦ ?_, ?_, tmpl_reg hl5 (show Leave.wEnd.S0.reg .r15 = some (.lit 0) by decide +kernel), ?_, fun t ↦ ?_, fun t ht ↦ absurd ht (Nat.not_lt_zero _)⟩)
  · match t with
    | 0 => rw [e4 0 (by decide), e3 0 (by decide)]; exact g2
    | 1 => rw [e4 1 (by decide)]; exact g3
    | 2 => exact g4
  · rw [show reg st5.data .r13 = reg st4.data .r13 from tmpl_reg hl5 (show Leave.wEnd.S0.reg .r13 = some (.var 19) by decide +kernel), r4, r3, r2, r1]
    exact h.r13
  · exact (tmpl_reg hl5 (show Leave.wEnd.S0.reg .r14 = some (.ptr 0 ((648 + 8 : Nat) : Int)) by decide +kernel)).trans (frame_ptr H hrs4 648)
  · have key : ∀ (o v : Nat), hasWord (Leave.cut 6363 0 []) Leave.wEnd.S0 0 (o + 8) (.ptr 0 ((v + 8 : Nat) : Int)) = true → FW m0 st5.data o (gf m0 v).toNat := fun o v hw ↦ by
      have := tmpl_word H hrs4 hl5 hw
      rwa [frame_ptr H hrs4 v] at this
    match t with
    | 0 => exact key 648 1808 (by decide +kernel)
    | 1 => exact key 656 1912 (by decide +kernel)
    | 2 => exact key 664 2016 (by decide +kernel)

end

end ProverAsm.Bus.X64.Products.Round

#guard_axioms ProverAsm.Bus.X64.Products.Round.leave
