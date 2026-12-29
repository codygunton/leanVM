module

public import ProverX64V3Clmul.Execute.WalkMem.CalleesIn
public import ProverX64V3Clmul.Execute.WalkMem.Callee.Swap
public import ProverX64V3Clmul.Hints.Extend.GrowDef
public import ProverX64V3Clmul.Runtime.GrowOneAborts
import ProverAsm.Heavy

/-!
# `RawVec<u32>::grow_one` on the unwritten reads, as a call on the `Mem` (x86-64)

`readsGrowOne_spec`: `grow_one`'s contract (`GrowOneAbortFor`, 4-byte elements aligned to `4`) on the
`Mem`'s `Vec<u32>` at `24` gives `ReadsGrowOneSpecIn`, with the same stack: the `Vec`'s block swapped
for the grown one, which holds the reads. `readsGrowOne_of_contracts`: from the placed code.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Swap

open ProverX64V3Clmul.Runtime (GrowOneAbortFor GrowFits)
open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Statement.RawVec (GrowOnePreFor)
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem.E2.Callee
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt inRange_of_off wAgree0 wAgreeLit CellAt.agree
  RawVecAt.agree vec_elem_agree)
open ProverX64V3Clmul.Execute.SegRun (PagesAt pageCells)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow)

public section

/-- A `Vec`'s block, when it has one, is not empty. -/
theorem block4_pos {hv : VecHdr} {b : Region} (hb : b ∈ hv.block 4) : 0 < b.2 := by
  unfold VecHdr.block at hb
  split at hb
  · exact absurd hb List.not_mem_nil
  · rename_i hc
    rw [List.mem_singleton] at hb
    subst hb
    have : hv.cap.toNat ≠ 0 := fun h0 ↦ hc (BitVec.eq_of_toNat_eq h0)
    show 0 < 4 * hv.cap.toNat
    omega

theorem block4_pairwise {hv : VecHdr} {R : Region → Region → Prop} : (hv.block 4).Pairwise R := by
  unfold VecHdr.block
  split <;> simp

/-- **`grow_one`'s precondition on the unwritten reads**, from a call on the `Mem`. -/
theorem readsGrowPre [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {ma : BitVec 64}
    {hm : MemHdrs} {x : Mem GPow} {tb : Option GPowHdr} {m : MachineData}
    (P : MemCallPre0 rt S σ ma hm x tb m) (hdi : reg m .rdi = ma + 24#64) :
    GrowOnePreFor 4 rt S σ hm.rd m := by
  have hnwM := P.noWrap
  have hsub : ∀ {p}, InRange (ma + 24#64) 16 p → InRange ma memBytes p := fun hp ↦
    inRange_of_off (o := 24) (k := 16) hnwM (by decide) hp
  have hrd : ∀ {b}, b ∈ hm.rd.block 4 → b ∈ memRegions ma hm x := fun hb ↦
    List.mem_cons_of_mem _ (mem_blocks_rd hb)
  have hD := List.pairwise_cons.1 P.disj.2
  unfold GrowOnePreFor
  rw [hdi]
  refine ⟨P.df, P.rt, ⟨P.full.reads.1.1, P.full.reads.1.2.1⟩, ?_, fun b hb ↦
    P.live b (mem_blocks_rd hb), Grow.disjoint_cons2
      (E3.sub_noWrap (o := 24) (n := 16) hnwM (by decide) (by decide)) P.stack_noWrap
      (fun b hb ↦ P.disj.1 b (hrd hb))
      (E3.sub_apart (o := 24) (n := 16) hnwM (by decide) (by decide) (P.stack _ List.mem_cons_self))
      (fun b hb ↦ E3.sub_apart (o := 24) (n := 16) hnwM (by decide) (by decide)
        (hD.1 b (mem_blocks_rd hb)))
      (fun b hb ↦ KeccakGkr.apart_symm (P.stack b (hrd hb))) block4_pairwise,
    fun p ⟨r, hr, hp⟩ ↦ ?_, fun l hl i hi hp ↦ P.got _ List.mem_cons_self l hl i hi (hsub hp)⟩
  · by_cases hc : hm.rd.cap = 0
    · rw [hc]
      decide
    · have hb : (hm.rd.ptr, 4 * hm.rd.cap.toNat) ∈ hm.rd.block 4 := by
        simp only [VecHdr.block, hc, ↓reduceIte, List.mem_singleton]
      exact (P.rt.2.2.1.2.2 _ (P.live _ (mem_blocks_rd hb)).1).2.2.2.1
  · rw [List.mem_singleton] at hr
    subst hr
    exact P.notOwned p ⟨_, List.mem_cons_self, hsub hp⟩

variable [Host] {rt : Runtime} {S : Nat}

/-- **`RawVec<u32>::grow_one` on the unwritten reads as a call on the `Mem`**: `ReadsGrowOneSpecIn`. -/
theorem readsGrowOne_spec (hg : GrowOneAbortFor u32GrowOneLabel 4 4 rt S) : ReadsGrowOneSpecIn rt S := by
  intro σ hm x tb ma m ⟨P', hdi, hsz, hlt⟩
  have P := P'.pre0
  have hnwM := P.noWrap
  refine (hg σ hm.rd m ⟨readsGrowPre P hdi, by unfold GrowFits; omega⟩).mono fun st hs ↦
    hs.imp_left fun ⟨h1, h2, hQ⟩ ↦ ⟨h1, h2, ?_⟩
  obtain ⟨σ', h', hrt, hhdr, hcapE, -, -, -, hcopy, hl, hmv, hno, -, -, hdf⟩ := hQ
  rw [hdi] at hrt hhdr hno
  have hcap : h'.cap.toNat = max (2 * hm.rd.cap.toNat) 4 := hcapE
  -- Offsets of the `Mem` off the `RawVecInner`'s 16 bytes.
  have hnot : ∀ i < memBytes, (i < 24 ∨ 40 ≤ i) →
      ¬ InRange (ma + 24#64) 16 (ma + BitVec.ofNat 64 i) := fun i hi h ↦
    struct_not_in (o := 24) (k := 16) hnwM hi (by decide) (by omega)
  have R : SwapRun rt S σ σ' ma hm x (InRange (ma + 24#64) 16) (hm.rd.block 4) (h'.block 4)
      (noRd hm x) m st.data := {
    df := hdf
    rt := hrt
    wm := fun p hp ↦ inRange_of_off (o := 24) (k := 16) hnwM (by decide) hp
    site := fun i hi ↦ hnot i (by unfold memBytes; omega) (by omega)
    wmOwn := fun p hp ↦ hno p ⟨_, List.mem_singleton_self _, hp⟩
    perm := blocks_perm_rd hm x
    swap := fun b ↦ by
      rw [hl, List.mem_append, mem_foldl_erase_block (by decide) P.rt.2.2.1.2.1]
      exact or_comm
    src := fun p ⟨b, hb, hp⟩ ↦ by
      rcases hmv with he | hall
      · exact .inr (.inr ⟨b, he ▸ hb, hp⟩)
      · have := ((hall b hb).2.2 _ hp).1
        rwa [add_sub_toNat'] at this
    pos := fun b hb ↦ block4_pos hb
    apart := block4_pairwise }
  have hK : ∀ {r}, r ∈ noRd hm x → AgreeAt m.dmem st.data.dmem r.1 r.2 := fun hr ↦
    R.keep_agree P hr
  have hM0 : AgreeAt m.dmem st.data.dmem ma 24 := fun i hi ↦
    R.struct_same P (by unfold memBytes; omega) (hnot i (by unfold memBytes; omega) (.inl hi))
  have hpg : ∀ i < x.pages, (hm.pg i, pageBytes) ∈ noRd hm x := fun i hi ↦ by
    simp only [noRd, List.mem_append]
    exact .inl (.inl (.inl (.inr (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))))
  have hpages : PagesAt st.data.dmem ma hm.pt hm.pg x.pages x.cells := by
    obtain ⟨hh, hlen, hle, hptr, hcell⟩ := P.full.mem.pages
    exact ⟨RawVecAt.agree hh (hM0.sub0 (by decide)), wAgreeLit 16 hlen hM0 (by decide), hle,
      fun i hi ↦ wAgree0 (hptr i hi)
        (vec_elem_agree (fun r hr ↦ hK (by simp [noRd, hr])) hle hi) (by decide),
      fun c hc ↦ CellAt.agree (hcell c hc) (cell_sub (hK (hpg _ (by
        rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]
        exact hc))))⟩
  have hreads : MemReadsAt st.data.dmem (ma + 24#64) h' x.unwrittenReads := by
    refine ⟨⟨hhdr.1, hhdr.2, ?_, by omega⟩, fun i hi ↦
      ExtendProof.wordAt_of_copy hcopy (P.full.reads.2 i hi) (by omega)⟩
    have e : ma + 24#64 + 16#64 = ma + BitVec.ofNat 64 40 := by
      rw [BitVec.add_assoc]
      rfl
    have hw := P.full.reads.1.2.2.1
    rw [e] at hw ⊢
    exact wAgree0 hw (R.struct_agree P (o := 40) (k := 8) (by decide) fun i h1 h2 ↦
      hnot i (by unfold memBytes; omega) (.inr h1)) le_rfl
  have hfull := P.full.regrow (fun h0 ↦ (P.emptyGroup h0).2.1)
    (fun i hi h1 _ ↦ R.struct_same P hi (hnot i hi (.inr (by omega))))
    (fun r hr ↦ hK (by simp [noRd, hr])) (fun r hr ↦ hK (by simp [noRd, hr]))
    (fun r hr ↦ hK (by simp [noRd, hr])) (R.empty_agree P) hpages le_rfl P.full.ptCap P.full.ptForm
    (wAgree0 P.full.mem.used (R.struct_agree P (o := 736) (k := 8) (by decide) fun i h1 h2 ↦
      hnot i (by unfold memBytes; omega) (.inr (by omega))) le_rfl)
    P'.held.full.linksLt P.full.mem.usedLe hreads
  exact MemCallPost.of_swap P R hfull (blocks_perm_rd { hm with rd := h' } x) rfl rfl
    (show x.unwrittenReads.size < h'.cap.toNat by omega)

/-- **`RawVec<u32>::grow_one` on the unwritten reads**, from its placed code: 128 bytes of stack above the
allocator's `S0`. -/
theorem readsGrowOne_of_contracts {S0 k kf : Nat} (hp : Placed ProverX64V3Clmul.Std.RawVecGrowOne7.code k)
    (hpf : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code kf) (hmal : MallocSpec rt S0) (hre : ReallocSpec rt S0)
    (hS : S0 + 128 ≤ S) : ReadsGrowOneSpecIn rt S :=
  readsGrowOne_spec (ProverX64V3Clmul.Runtime.u32_abort hp
    (ProverAsm.Runtime.X64.FinishGrow.fg_spec hpf hmal hre (Nat.le_refl _)) (by omega))

#guard_axioms readsGrowOne_spec
#guard_axioms readsGrowOne_of_contracts

end

end ProverX64V3Clmul.Execute.WalkMem.Swap
