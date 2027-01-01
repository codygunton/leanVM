module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Swap
public import ProverX64V3Clmul.Hints.LogMiss.Insert
public import ProverX64V3Clmul.Hints.Closure.Model
public import ProverAsm.Heavy
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Index::insert` on the g-power table's index, as a call on the `Mem` (x86-64)

`memNote_spec`: `Index::insert`'s contract (`Hints.InsertAllocSpec`) on the index at `72` in the `Mem`
gives `MemNoteSpec`, with `insertFrame` bytes more of stack: `GPow::note`'s call for a covered
exponent whose power is not in the index, the index's two blocks swapped for the new ones (the same
ones unless the index grew).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.Swap

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.WalkMem.E2.Callee
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.get inRange_of_off u32Arg)
open ProverAsm.Model.Execute (Mem)
open ProverAsm.Model.Hints (GPow Index)
open LeanVM.Parameters

@[expose] public section

/-- The `Mem`'s blocks but the g-power table's index's. -/
def noIndex (h : MemHdrs) (x : Mem GPow) : List Region :=
  h.base x ++ ([(h.gh.strides, 8 * h.gh.cap.toNat)] ++ h.gh.coarse.blocks x.g.coarse.slots.size)

end

public section

/-- The `Mem`'s blocks, the index's first. -/
theorem blocks_index (h : MemHdrs) (x : Mem GPow) :
    (h.blocks x).Perm (h.gh.index.blocks x.g.index.slots.size ++ noIndex h x) := by
  have e : h.blocks x = h.base x ++ ([(h.gh.strides, 8 * h.gh.cap.toNat)] ++
      h.gh.index.blocks x.g.index.slots.size ++ h.gh.coarse.blocks x.g.coarse.slots.size) := rfl
  rw [e]
  refine List.perm_iff_count.2 fun a ↦ ?_
  simp only [noIndex, List.count_append]
  omega

/-- The index's address, from the `Mem`'s and from the g-power table's. -/
theorem index_addr (ma : BitVec 64) : ma + 72#64 = ma + 48#64 + BitVec.ofNat 64 indexOff := by
  rw [BitVec.add_assoc]
  rfl

/-- An index's blocks are not empty. -/
theorem index_blocks_pos {h : IndexHdr} {t : Index} (ht : t.WF) {b : Region}
    (hb : b ∈ h.blocks t.slots.size) : 0 < b.2 := by
  have h2 := FindProof.two_le_of_pow ht.pow
  simp only [IndexHdr.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl <;> dsimp only <;> omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {ma : BitVec 64} {hm : MemHdrs}
  {x : Mem GPow} {tb : Option GPowHdr} {m : MachineData}

/-- **`Index::insert`'s precondition from a call on the `Mem`**, RDI the index, RSI the power `y`, not
zero and not in the index. -/
theorem notePre (P : MemCallPre rt (S + insertFrame) σ ma hm x tb m) (hS : insertFrame ≤ S)
    (hdi : reg m .rdi = ma + 72#64) (hy0 : (⟨UInt64.ofBitVec (reg m .rsi)⟩ : K) ≠ 0)
    (hy : ∀ j, ¬ x.g.index.Mem ⟨UInt64.ofBitVec (reg m .rsi)⟩ j) :
    InsertPre rt S σ hm.gh.index x.g.index m := by
  obtain ⟨⟨hbl, hmap, hdisj, hno, hgot⟩, -, -⟩ := P.gpowHeap
  have hnwG : NoWrap (ma + 48#64) gpowBytes :=
    hdisj.1 (gpowReg ma) (List.mem_cons_of_mem _ List.mem_cons_self)
  have hsubl : (hm.gh.index.blocks x.g.index.slots.size).Sublist (hm.gh.blocks x.g) := by
    simp only [GPowHdr.blocks, IndexHdr.blocks, List.cons_append, List.nil_append]
    exact (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))).cons _
  have hsub : ∀ {q}, InRange (ma + 48#64 + BitVec.ofNat 64 indexOff) indexBytes q →
      InRange (ma + 48#64) gpowBytes q := fun hq ↦ inRange_of_off hnwG (by decide) hq
  have hto : (ma + 48#64 + BitVec.ofNat 64 indexOff).toNat = (ma + 48#64).toNat + indexOff :=
    E3.sub_toNat (n := indexBytes) hnwG (by decide) (by decide)
  rw [InsertPre, hdi, index_addr]
  refine ⟨P.rt, (by call_rule P.df), hS, P.held.full.gpow.2.2.2.1, P.held.full.inv.index_wf,
    ⟨fun b hb ↦ hbl b (hsubl.subset hb), E3.sub_mapped (N := gpowBytes) (o := indexOff)
        (n := indexBytes) hmap (by decide),
      LogMissProof.Disjoint.restrict hdisj hsubl
        (by show (ma + 48#64).toNat ≤ (ma + 48#64 + BitVec.ofNat 64 indexOff).toNat; omega) ?_,
      fun q ⟨r, hr, hq⟩ ↦ ?_, fun l hl i hi hq ↦ hgot l hl i hi (hsub hq)⟩, hy0, hy⟩
  · show (ma + 48#64 + BitVec.ofNat 64 indexOff).toNat + indexBytes ≤ (ma + 48#64).toNat + gpowBytes
    rw [hto]
    simp only [indexOff, indexBytes, gpowBytes]
    omega
  · rw [List.mem_singleton] at hr
    subst hr
    exact hno q ⟨_, List.mem_singleton_self _, hsub hq⟩

end

variable [Host] {rt : Runtime} {S : Nat}

/-- **`Index::insert` as a call on the `Mem`**: `MemNoteSpec`. -/
theorem memNote_spec (hI : InsertAllocSpec rt S) (hS : insertFrame ≤ S) :
    MemNoteSpec rt (S + insertFrame) := by
  intro σ hm x tb ma k m ⟨P', hdi, hk, hcov, hfind, hsi, hdx⟩
  have P := P'.pre0
  have hnwM := P.noWrap
  have hinv := P'.held.full.inv
  have hkey : (⟨UInt64.ofBitVec (reg m .rsi)⟩ : K) = x.g.pow k := by rw [hsi]
  have hkx : ((reg m .rdx).setWidth 32).toNat = k := hdx
  have hy0 : x.g.pow k ≠ 0 := by
    rw [hinv.pow_eq hcov]
    exact ProverAsm.Model.Hints.gpow_ne_zero k
  have hnone : ∀ j, ¬ x.g.index.Mem (x.g.pow k) j :=
    (Index.find_eq_none_iff hinv.index_wf).mp (Option.isNone_iff_eq_none.mp hfind)
  refine (hI σ hm.gh.index x.g.index (Nat.lt_of_le_of_lt hinv.index_size (by decide)) m
    (notePre P' hS hdi (by rwa [hkey]) (by rwa [hkey]))).mono
    fun st hs ↦ hs.imp_left fun ⟨h1, h2, hQ⟩ ↦ ⟨h1, h2, ?_⟩
  rw [InsertPost, hdi, hkey, hkx] at hQ
  obtain ⟨hdf, σ', hi, hrt, hno, hix, hsw, -, hmv, -⟩ := hQ
  -- The table with the power announced.
  have enote : x.g.note k = { x.g with index := x.g.index.insert (x.g.pow k) k } := by
    rw [ClosureProof.note_eq hcov]
    simp only [hfind, ↓reduceIte]
  have hinv' : ({ x.g with index := x.g.index.insert (x.g.pow k) k } : GPow).Inv :=
    enote ▸ (hinv.note hk).1
  have hwf' : (x.g.index.insert (x.g.pow k) k).WF := hinv'.index_wf
  generalize x.g.index.insert (x.g.pow k) k = ti at *
  have hin : ∀ {p}, InRange (ma + 72#64) indexBytes p → InRange ma memBytes p := fun hp ↦
    inRange_of_off (o := 72) (k := indexBytes) hnwM (by decide) hp
  have hnot : ∀ i < memBytes, (i < 72 ∨ 128 ≤ i) →
      ¬ InRange (ma + 72#64) indexBytes (ma + BitVec.ofNat 64 i) := fun i hi h ↦
    struct_not_in (o := 72) (k := indexBytes) hnwM hi (by decide)
      (by unfold indexBytes; omega)
  have hlive : ∀ {b}, b ∈ hi.blocks ti.slots.size → b ∈ σ'.live := fun hb ↦ (hsw _).2 (.inr hb)
  have R : SwapRun rt (S + insertFrame) σ σ' ma hm x (InRange (ma + 72#64) indexBytes)
      (hm.gh.index.blocks x.g.index.slots.size) (hi.blocks ti.slots.size) (noIndex hm x) m st.data := {
    df := hdf
    rt := hrt
    wm := fun p hp ↦ hin hp
    site := fun i hi ↦ hnot i (by unfold memBytes; omega) (by omega)
    wmOwn := fun p hp ↦ hno p ⟨_, List.mem_singleton_self _, hp⟩
    perm := blocks_index hm x
    swap := hsw
    src := fun p ⟨b, hb, hp⟩ ↦ by
      rcases hmv with he | hall
      · exact .inr (.inr ⟨b, he ▸ hb, hp⟩)
      · have := ((hall b hb).2.2 _ hp).1
        rwa [add_sub_toNat'] at this
    pos := fun b hb ↦ index_blocks_pos hwf' hb
    apart := by
      refine .cons (fun b hb ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)
      rw [List.mem_singleton] at hb
      subst hb
      refine KeccakGkr.apart_of_pairwise hrt.2.2.1.2.1 (hlive (by simp [IndexHdr.blocks]))
        (hlive (by simp [IndexHdr.blocks])) fun he ↦ ?_
      have h16 : 16 * ti.slots.size = ti.slots.size := congrArg Prod.snd he
      have := FindProof.two_le_of_pow hwf'.pow
      omega }
  have hgp : GPowAt st.data.dmem (ma + 48#64) { hm.gh with index := hi } { x.g with index := ti } := by
    refine LogMissProof.GPowAt.of_index P.full.gpow (index_addr ma ▸ hix) (fun p hp ↦ ?_)
      (E3.sub_noWrap (o := 48) (n := gpowBytes) hnwM (by decide) (by decide))
    rcases hp with ⟨hp, hpi⟩ | ⟨r, hr, hp⟩
    · have hpm := P'.held.gpow_sub hp
      exact R.same (P.region_ok List.mem_cons_self hpm) (by rwa [index_addr])
        (R.not_old P List.mem_cons_self hpm)
    · refine (R.keep_agree P (r := r) (List.mem_append_right _ ?_)).get hp
      simpa using hr
  have hfull := P'.held.full.withG (fun h0 ↦ (P.emptyGroup h0).2.1)
    (fun i hi h ↦ R.struct_same P hi (hnot i hi (by omega)))
    (fun r hr ↦ R.keep_agree P (List.mem_append_left _ hr)) (R.empty_agree P) hgp hinv'
  have ex : x.gNote k = { x with g := { x.g with index := ti } } := by
    show ({ x with g := x.g.note k } : Mem GPow) = _
    rw [enote]
  rw [ex]
  exact MemCallPost.of_swap P R hfull (blocks_index { hm with gh := { hm.gh with index := hi } }
    { x with g := { x.g with index := ti } }) rfl rfl trivial

#guard_axioms memNote_spec

end

end ProverX64V3Clmul.Execute.WalkMem.Swap
