module

public import ProverAsm.Contract.Prove.WarmEnd
public import ProverAsm.Commit.X64.Ood.Entry.DropStep
import ProverAsm.Heavy

/-!
# From 2656 to 2658: the trace is dropped

`EndAt.drop`: after `drop_glue::<Trace>` the facts of 2656 (`EndAt`) hold with no block of the trace left, for the
runtime that took its blocks back. `EndAt.toReturn`: the machine reaches 2658 with them.

**Open.** The contracts of the drop (`DropTraceSpecNoStop`) and the facts at 2656.
-/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Commit.X64.Ood.Entry
open ProverAsm.Commit.X64.Ood (shared_back)
open ProverAsm.Commit.X64.Keep (OffHeap)
open ProverAsm.Contract.Transcript (ivAddr piBytes ProveSizes)
open ProverAsm.Layout.X64.Build.Back
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

public section

/-- `TABLES` with the same buffers live for another reason. -/
theorem gPowMem_live [Kraken.Labels] {L L' : BitVec 64 × Nat → Prop} {d : DataMem} (h : GPowTablesMem L d)
    (hb : ∀ b ∈ gPowBlocks d, L' b) : GPowTablesMem L' d := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, h4.imp_right fun ⟨h0, hv⟩ ↦ ⟨h0, fun k hk ↦ ?_⟩⟩
  obtain ⟨bf, cp, hc, hq, hl, hle, -, hks⟩ := hv k hk
  refine ⟨bf, cp, hc, hq, hl, hle, hb _ ?_, hks⟩
  rw [gPowBlocks_built h0.2]
  refine List.mem_map.mpr ⟨k, List.mem_range.mpr hk, ?_⟩
  rw [(ProverAsm.Bus.X64.wordAt_of_usizeAt hq).2, (ProverAsm.Bus.X64.wordAt_of_usizeAt hc).2, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

/-- What the code after the build reads is data memory. -/
theorem lateReads_some [Kraken.Labels] {S : Nat} {σ : RtState} {bs : List (BitVec 64 × Nat)}
    {iv pi : LeanVM.Protocol.Digest256} {p w : BitVec 64} {len : Nat} {m : MachineData}
    (h : LateIn S σ bs iv pi p len w m) (q : BitVec 64) (hq : InRegions (lateReads p len w m) q) :
    (m.dmem.get? q).isSome := by
  obtain ⟨r, hr, hx⟩ := hq
  obtain ⟨i, hi, rfl⟩ := range_offset hx
  have some : ∀ {x : BitVec 64} {b : List UInt8} {n : Nat}, BytesAt m.dmem x b → b.length = n → i < n →
      (m.dmem.get? (x + BitVec.ofNat 64 i)).isSome := fun hb he hn ↦
    Option.isSome_iff_exists.mpr ⟨_, hb i (he.symm ▸ hn)⟩
  unfold lateReads at hr
  rcases List.mem_cons.mp hr with rfl | hr
  · exact h.size.items i hi
  rcases List.mem_cons.mp hr with rfl | hr
  · exact some h.iv (ProverAsm.Commit.X64.Finish.length_digestBytes iv) hi
  rcases List.mem_cons.mp hr with rfl | hr
  · exact some h.pi (piBytes_len pi) hi
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
  exact some (h.size.consts c hc).1 rfl hi

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' σd : RtState} {tb : BitVec 64} {tlsOff : Nat}
  {a : BuildArgs} {T : Nat} {pool wp : BitVec 64} {sc : Scratches} {w : ProverAsm.Model.Witness.Columns.StackWitness}
  {Q : BitVec 64 × BitVec 64} {iv pi : LeanVM.Protocol.Digest256} {p : BitVec 64} {hold bs : List (BitVec 64 × Nat)}
  {m m1 m2 : MachineData} {q : BitVec 64}
variable (E : EndAt rt S σ σ' T pool wp tb tlsOff sc a w Q iv pi p hold bs m m1)
  (t : TraceEnd S σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc a w.q.toList bs m m1)
  (Z : Quiet (lendRt rt bs) S (lend σ' bs) [] noVec m1 σd m2)

local notation "cell" => tb + addrOf workerIdDtpoffLabel

include Z in
/-- A byte that the drop does not write. -/
theorem drop_same (hm : (m1.dmem.get? q).isSome) (ho : ¬ σ'.own q) (hb : ¬ InRegions bs q) (hs : ¬ scratchRet m1 S q) :
    m2.dmem.get? q = m1.dmem.get? q := Z.same q (by
  rintro ((h | h) | h | h | ⟨_, h, -⟩)
  · exact ho h
  · exact hb h
  · exact ProverAsm.Runtime.not_none_of_some hm h
  · exact hs h
  · cases h)

include E t Z

/-- A live block that is none of the trace's, off the stack, stays live, with its bytes. -/
theorem drop_block {b : BitVec 64 × Nat} (hb : b ∈ σ'.live) (hn : b ∉ bs)
    (hs : ∀ q, InRange b.1 b.2 q → ¬ scratchRet m1 S q) :
    b ∈ σd.live ∧ ∀ q, InRange b.1 b.2 q → m2.dmem.get? q = m1.dmem.get? q := by
  have hla := E.state.rt.2.2.1
  refine ⟨Z.live _ (mem_lend.mpr ⟨hb, hn⟩), fun q hq ↦ drop_same Z (live_isSome hla hb hq) ?_ (fun ⟨c, hc, hx⟩ ↦ ?_)
    (hs q hq)⟩
  · obtain ⟨i, hi, rfl⟩ := range_offset hq
    exact hla.1 b hb i hi
  · exact hn (live_eq hla hb (t.lend.live c hc) hq hx ▸ hc)

omit E in
/-- A mapped byte off the heap stays one. -/
theorem drop_heap (hm : (m1.dmem.get? q).isSome) (ho : OffHeap σ' q) :
    (m2.dmem.get? q).isSome ∧ OffHeap σd q := by
  have hb : ¬ InRegions bs q := fun ⟨b, hb, hx⟩ ↦ ho.2 b (t.lend.live b hb) hx
  obtain ⟨h1, h2⟩ := Z.byte (q := q) ⟨hm, fun hx ↦ hx.elim ho.1 hb⟩
  refine ⟨h1.1, h1.2, fun b hb hx ↦ ?_⟩
  rcases Z.newLive b hb with hl | hl
  · exact ho.2 b (mem_lend.mp hl).1 hx
  · exact h2 ⟨b, hl, hx⟩

omit Z in
theorem drop_frameLend : FragmentFrame (lend σ' bs) pool wp cell T sc S 2888 [] m1 [] :=
  frame_lend E.state.frame E.state.rt.2.2.1 t.lend

/-- A word of the frame. -/
theorem drop_word {k : Nat} (h1 : 8 ≤ k) (h2 : k + 8 ≤ 2888) : frameWord m2 k = frameWord m1 k :=
  quiet_word Z no_slots.1 E.state.rt.1 E.state.eight (drop_frameLend E t) ⟨h1, h2⟩ fun _ h ↦ by cases h

/-- The bytes of the frame but its first eight. -/
theorem drop_frame {k i : Nat} (h1 : 8 ≤ k) (h2 : k + i < 2888) :
    m2.dmem.get? (frameAt m1 k + BitVec.ofNat 64 i) = m1.dmem.get? (frameAt m1 k + BitVec.ofNat 64 i) := by
  have hF := E.state.frame
  have hf : Fragment.InFrag m1 2888 (frameAt m1 k + BitVec.ofNat 64 i) :=
    inFrag_slot (o := k) (n := i + 1) (by omega) (by omega)
  refine drop_same Z (hF.isSome E.state.rt.1 E.state.eight hf) (hF.byte hf).1
    (fun hx ↦ t.lend.frame E.state.rt.2.2.1 hF hx hf) fun hx ↦ ?_
  have h3 := hF.2.1
  have h4 := E.state.rt.1.1
  have e1 := Fragment.sub_toNat (x := rspOf m1) (n := S) h4
  unfold NoWrap at h3
  have e2 : (frameAt m1 k + BitVec.ofNat 64 i).toNat = (rspOf m1).toNat + (k + i) := by
    rw [frameAt_add]
    exact num_add (by omega)
  unfold scratchRet at hx
  rw [NativeRustcX64.Sym.inRange_iff (by omega), e2] at hx
  omega

/-- The runtime and the pool over the drop. -/
theorem drop_dispatch : DispatchRt (lendRt rt bs) (lend σ' bs) σd pool wp cell T sc [] sc.lines m1 m2 :=
  Z.dispatchRt no_slots.1 (poolReady_lend E.state.ready E.state.rt.2.2.1 t.lend) (drop_frameLend E t)

/-- **The message's block** is as it was. -/
theorem drop_msg : (Q.2, 8 * Q.1.toNat) ∈ σd.live ∧
    ∀ q, InRange Q.2 (8 * Q.1.toNat) q → m2.dmem.get? q = m1.dmem.get? q := by
  have hb := E.state.block
  have ho := E.state.off
  rw [E.msg] at hb ho
  refine drop_block E t Z hb (fun hx ↦ ?_) fun q hq ↦ (ho q hq).1
  have h0 := inRange_self (a := Q.2) (E.state.rt.2.2.1.2.2 _ hb).2.2.2.2.1
  refine t.lend.reads Q.2 ⟨_, hx, h0⟩ ⟨_, List.mem_cons_self, ?_⟩
  rw [E.msg, E.msgLen]
  exact h0

/-- **`LateState` after the drop.** `hi`: the runtime's invariant at `rt` itself. -/
theorem drop_state (hi : rt.Inv σd m2.dmem) (hdf : m2.df = false) :
    LateState rt (imageM m) S σd T pool wp cell sc w.q.toList Q.1.toNat m2 := by
  have H := E.state
  have hla := H.rt.2.2.1
  have hD := drop_dispatch E t Z
  have hscr : ∀ q, scratchRet m2 S q → scratchRet m1 S q := fun q hq ↦ by
    unfold scratchRet at hq ⊢
    rwa [Z.rsp] at hq
  have hfr : ∀ q, Fragment.InFrag m2 2888 q → Fragment.InFrag m1 2888 q := fun q hq ↦ by
    unfold Fragment.InFrag Fragment.fragBase at hq ⊢
    rwa [Z.rsp] at hq
  have hsh : ∀ q, ¬ InRegions bs q → Shared σd T pool wp cell sc m2.dmem q → Shared σ' T pool wp cell sc m1.dmem q :=
    fun q _ hq ↦ shared_back hD hq
  have wd := fun {k} (h1 : 8 ≤ k) (h2 : k + 8 ≤ 2888) ↦ drop_word E t Z h1 h2
  have hmsg : proveCommitLoc.msg m2 = Q.2 := by
    rw [← E.msg]
    exact congrArg (BitVec.ofNat 64) (wd (k := 1832) (by decide) (by decide))
  obtain ⟨hlv, hby⟩ := drop_msg E t Z
  have hfix : ∀ q, FixedByte q → (m1.dmem.get? q).isSome := fun q ⟨r, hr, hx⟩ ↦
    BarFix.mapped (E.image r (List.mem_append_left _ (List.mem_append_left _ hr))).1 hx
  have hit := H.itOk
  have hitb : ∀ q, InRange (itR sc).1 (itR sc).2 q → ¬ InRegions bs q := fun q hq ⟨b, hb, hx⟩ ↦
    (hit.2 q hq).2 b (t.lend.live b hb) hx
  have hF : FragmentFrame σd pool wp cell T sc S 2888 [] m2 [] := by
    have hs : ∀ q, InRegions bs q → ¬ scratchRet m1 S q := fun q ⟨b, hb, hq⟩ ↦
      Fragment.not_scratchRet_of_offStack H.rt.1 (t.regions.1 b (List.mem_cons_of_mem _ hb)).1 hq
    exact Z.frame (rtPre_lend H.rt t.lend hs) H.eight no_slots.1 (poolReady_lend H.ready hla t.lend)
      (drop_frameLend E t) (bs := []) (fun _ h ↦ by cases h) List.not_mem_nil
  have hRt : RtPre rt S σd m2 := by
    have hs : ∀ q, InRegions bs q → ¬ scratchRet m1 S q := fun q ⟨b, hb, hq⟩ ↦
      Fragment.not_scratchRet_of_offStack H.rt.1 (t.regions.1 b (List.mem_cons_of_mem _ hb)).1 hq
    obtain ⟨h1, -, h2⟩ := Z.rtPre (rtPre_lend H.rt t.lend hs)
    exact ⟨h1, hi, h2⟩
  exact {
    rt := hRt
    eight := H.eight
    df := hdf
    align := by rw [Z.rsp]; exact H.align
    ready := hD.2.2.1
    frame := hF
    image := ⟨fun q hq ↦ by
        have hm := hfix q hq
        have ho := H.image.heap q hq
        have hs := H.image.stack q hq
        exact (drop_same Z hm ho.1 (fun ⟨b, hb, hx⟩ ↦ ho.2 b (t.lend.live b hb) hx)
          (not_scratchRet_of H.rt.1 H.frame.1 H.frame.2.1 hs.1 hs.2)).trans (H.image.same q hq),
      fun q hq ↦ (drop_heap t Z (hfix q hq)
        (H.image.heap q hq)).2,
      fun q hq ↦ by
        unfold scratch Fragment.InFrag Fragment.fragBase
        rw [Z.rsp]
        exact H.image.stack q hq, H.image.workers⟩
    hole := fun q hq ↦ Z.hole q hq (H.hole q hq)
    inTask := H.inTask.of_agree fun i hi ↦ by
      have hq : InRange (itR sc).1 (itR sc).2 (sc.tbs 0 + addrOf inTaskDtpoffLabel + BitVec.ofNat 64 i) :=
        inRange_offset hi
      exact drop_same Z (hit.1.some _ hq) (hit.1.own _ hq) (hitb _ hq) (hit.1.stack _ hq)
    itOk := ⟨⟨hit.1.pos, hit.1.noWrap, hit.1.got,
        fun q hq ↦ (drop_heap t Z (hit.1.some q hq) ⟨hit.1.own q hq, (hit.2 q hq).2⟩).1,
        fun q hq ↦ (drop_heap t Z (hit.1.some q hq) ⟨hit.1.own q hq, (hit.2 q hq).2⟩).2.1,
        fun q hq hx ↦ hit.1.stack q hq (hscr q hx), fun q hq hx ↦ hit.1.shared q hq (hsh q (hitb q hq) hx),
        hit.1.scratch⟩,
      fun q hq ↦ ⟨fun hx ↦ (hit.2 q hq).1 (hfr q hx),
        (drop_heap t Z (hit.1.some q hq) ⟨hit.1.own q hq, (hit.2 q hq).2⟩).2.2⟩⟩
    live := (wd (by decide) (by decide)).trans H.live
    rate := by rw [wd (by decide) (by decide)]; exact H.rate
    sizes := by
      obtain ⟨s1, s2, s3, s4, s5, s6⟩ := H.sizes
      have e1 := wd (k := 1840) (by decide) (by decide)
      have e2 := wd (k := 1992) (by decide) (by decide)
      have e3 := wd (k := 2000) (by decide) (by decide)
      exact ⟨e1.trans s1, by rw [e2, e3]; exact s2, by rw [e2]; exact s3, by rw [e2]; exact s4, by rw [e3]; exact s5,
        by rw [e3]; exact s6⟩
    ks := by
      obtain ⟨h1, h2⟩ := H.ks
      rw [E.msg] at h1 h2
      rw [hmsg]
      refine ⟨h1, fun i hi ↦ (hby _ (inRange_offset ?_)).trans (h2 i hi)⟩
      rwa [ProverAsm.Commit.X64.Ood.ks_length, E.msgLen] at hi
    capLe := H.capLe
    block := by rw [hmsg]; exact hlv
    off := fun q hq ↦ by
      rw [hmsg] at hq
      have h := H.off q (by rw [E.msg]; exact hq)
      refine ⟨fun hx ↦ h.1 (hscr q hx), fun hx ↦ h.2.1 (shared_back hD hx), h.2.2⟩ }

omit [Host] E t Z in
theorem vecBlock_same {d d' : DataMem} {x : BitVec 64} {k : Nat} (h : ProverAsm.Contract.Prove.Moved d d' x x 16) :
    vecBlock d' x k = vecBlock d x k := by
  unfold vecBlock
  rw [(h.sub (o := 8) (k := 8) (by decide)).word, (h.take (k := 8) (by decide)).word]

/-- A `Vec`'s block in the frame. -/
theorem drop_vec {k e : Nat} (h1 : 8 ≤ k) (h2 : k + 16 ≤ 2888) :
    vecBlock m2.dmem (frameAt m1 k) e = vecBlock m1.dmem (frameAt m1 k) e :=
  vecBlock_same fun _ hi ↦ drop_frame E t Z h1 (by omega)

/-- **The `Witness`' blocks** are the same. -/
theorem drop_witness : witnessBlocks m2.dmem (proveBuildLoc.witness m) =
    witnessBlocks m1.dmem (proveBuildLoc.witness m) := by
  have ew : proveBuildLoc.witness m = frameAt m1 1824 := by
    show rspOf m + _ = rspOf m1 + _
    rw [E.rsp]
  have hold := E.owned
  have hoff := E.witnessOff
  rw [ew] at hold hoff ⊢
  have e1 := drop_vec E t Z (k := 1824) (e := 8) (by decide) (by decide)
  have e2 := drop_vec E t Z (k := 1848) (e := 24) (by decide) (by decide)
  have e3 := drop_vec E t Z (k := 1872) (e := 24) (by decide) (by decide)
  have f2 : off (frameAt m1 1824) 24 = frameAt m1 1848 := frameAt_add m1 1824 24
  have f3 : off (frameAt m1 1824) 48 = frameAt m1 1872 := frameAt_add m1 1824 48
  have inner : ∀ {k c : Nat}, vecBlock m1.dmem (frameAt m1 k) 24 ∈ witnessBlocks m1.dmem (frameAt m1 1824) →
      frameWord m1 k = c → ∀ j < c, vecBlock m2.dmem (off (vecBlock m1.dmem (frameAt m1 k) 24).1 (24 * j)) 8 =
        vecBlock m1.dmem (off (vecBlock m1.dmem (frameAt m1 k) 24).1 (24 * j)) 8 := fun {k c} hb hc j hj ↦ by
    refine vecBlock_same fun i hi ↦ ?_
    have hb2 : (vecBlock m1.dmem (frameAt m1 k) 24).2 = 24 * c := congrArg (24 * ·) hc
    show m2.dmem.get? (_ + BitVec.ofNat 64 (24 * j) + _) = m1.dmem.get? (_ + BitVec.ofNat 64 (24 * j) + _)
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact (drop_block E t Z (hold _ (List.mem_append_left _ (List.mem_append_left _ hb))) (hoff _ hb).1 (hoff _ hb).2).2
        _
      (inRange_offset (by rw [hb2]; omega))
  have m2' : vecBlock m1.dmem (frameAt m1 1848) 24 ∈ witnessBlocks m1.dmem (frameAt m1 1824) := by
    unfold witnessBlocks
    rw [f2]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have m3' : vecBlock m1.dmem (frameAt m1 1872) 24 ∈ witnessBlocks m1.dmem (frameAt m1 1824) := by
    unfold witnessBlocks
    rw [f3]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      List.mem_cons_self)))
  have i2 := inner m2' E.caps.1
  have i3 := inner m3' E.caps.2
  unfold witnessBlocks
  simp only [f2, f3, e1, e2, e3]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) rfl ?_) ?_
  · exact List.map_congr_left fun j hj ↦ i2 j (List.mem_range.mp hj)
  · exact List.map_congr_left fun j hj ↦ i3 j (List.mem_range.mp hj)

/-- **The facts of 2656 hold at 2658**, with no block of the trace. `hi`: the runtime's invariant at `rt` itself;
`hrbp`: the callee keeps RBP. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.EndAt.drop {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ}
    {steps : Array Step} {cold : Option Nat} {rt₀ : Runtime} {T₀ : Nat} {pool₀ wp₀ : BitVec 64} {sc0 : Scratches}
    (F : WarmStartAt cold rt₀ S σ tb tlsOff prog img steps a T₀ pool₀ wp₀ sc0 m)
    (hi : rt.Inv σd m2.dmem) (hdf : m2.df = false) (hrbp : reg m2 .rbp = reg m1 .rbp) :
    EndAt rt S σ σd T pool wp tb tlsOff sc a w Q iv pi p hold [] m m2 := by
  have H := E.state
  have hL := drop_state E t Z hi hdf
  have hla := H.rt.2.2.1
  have hD := drop_dispatch E t Z
  have hB := F.buildPre
  have hfr : ∀ k, frameAt m2 k = frameAt m1 k := fun k ↦ by
    unfold frameAt
    rw [Z.rsp]
  have wd := fun {k} (h1 : 8 ≤ k) (h2 : k + 8 ≤ 2888) ↦ drop_word E t Z h1 h2
  have hmsg : proveCommitLoc.msg m2 = Q.2 := by
    rw [← E.msg]
    exact congrArg (BitVec.ofNat 64) (wd (k := 1832) (by decide) (by decide))
  have hscr : ∀ q, scratchRet m2 S q ↔ scratchRet m1 S q := fun q ↦ by
    unfold scratchRet
    rw [Z.rsp]
  have h118 : ∀ q, scratchRet m1 S q → scratchRet m S q := fun q hq ↦ by
    unfold scratchRet at hq ⊢
    rwa [E.rsp] at hq
  -- the tables of powers
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hts, hta, -⟩ := id hB
  have hhead : ∀ i < 56, m2.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) =
      m1.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi56 ↦ by
    have hin : InRange (addrOf gPowTablesLabel) 56 (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := inRange_offset hi56
    refine drop_same Z (E.tables.2.1 i hi56) (E.tables.1 i hi56) (fun ⟨b, hb, hx⟩ ↦ ?_) fun hx ↦
      Fragment.not_scratchRet_of_offStack F.runtime.1 hts hin (h118 _ hx)
    rw [← t.same] at hb
    exact hta _ ⟨_, List.mem_singleton_self _, hin⟩ ⟨b, List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_append_right _ hb)), hx⟩
  have hgb : ∀ b ∈ gPowBlocks m1.dmem, b ∈ σd.live ∧ ∀ q, InRange b.1 b.2 q → m2.dmem.get? q = m1.dmem.get? q :=
    fun b hb ↦ drop_block E t Z (gPow_live E.tables hb) (E.tablesApart.freed b hb) fun q hq ↦
      E.tablesApart.stack q ⟨b, hb, hq⟩
  have hgs : gPowBlocks m2.dmem = gPowBlocks m1.dmem := gPowBlocks_same hhead
  have hgt : GPowTablesAt σd m2.dmem := by
    have hk : ∀ i < 56, (m2.dmem.get? (addrOf gPowTablesLabel + BitVec.ofNat 64 i)).isSome := fun i hi56 ↦ by
      rw [hhead i hi56]
      exact E.tables.2.1 i hi56
    have h0 : GPowTablesMem (· ∈ σd.live) m1.dmem := gPowMem_live E.tables.2 fun b hb ↦ (hgb b hb).1
    have hz : ∀ i < 56, ¬ σd.own (addrOf gPowTablesLabel + BitVec.ofNat 64 i) := fun i hi56 hx ↦ by
      rcases Z.own _ hx with (hx | ⟨b, hb, hx⟩) | hx
      · exact E.tables.1 i hi56 hx
      · rw [← t.same] at hb
        exact hta _ ⟨_, List.mem_singleton_self _, inRange_offset hi56⟩ ⟨b, List.mem_cons_of_mem _
          (List.mem_append_left _ (List.mem_append_right _ hb)), hx⟩
      · exact ProverAsm.Runtime.not_none_of_some (E.tables.2.1 i hi56) hx
    exact gPowTables_same ⟨hz, h0⟩ hhead fun q ⟨b, hb, hq⟩ ↦ (hgb b hb).2 q hq
  -- the layout
  have hlay0 : ∀ b ∈ layoutBlocks a.layout m1.dmem (frameAt m1 1896), b ∈ σd.live ∧
      ∀ q, InRange b.1 b.2 q → m2.dmem.get? q = m1.dmem.get? q := fun b hb ↦ by
    have hl := E.owned b (List.mem_append_left _ (List.mem_append_right _ hb))
    rw [E.layoutSame] at hb
    exact drop_block E t Z hl (E.layoutFree b hb) fun q hq hx ↦
      F.frame_off_live (F.layout_live hb).2 hq (inRange_le (h118 q hx) (show S + 8 ≤ S + 2888 by omega))
  have hmv : ProverAsm.Contract.Prove.Moved m1.dmem m2.dmem (frameAt m1 1896) (frameAt m2 1896) 208 := fun i hi' ↦ by
    rw [hfr]
    exact drop_frame E t Z (by decide) (by omega)
  have hbytes : ∀ q, InRegions (layoutBlocks a.layout m1.dmem (frameAt m1 1896)) q →
      m2.dmem.get? q = m1.dmem.get? q := fun q ⟨b, hb, hq⟩ ↦ (hlay0 b hb).2 q hq
  have hlsame := layoutBlocks_move E.layoutAt hmv hbytes
  -- the seed
  have hFL := drop_frameLend E t
  obtain ⟨z1, z2, z3⟩ := E.lateIn.drop Z H.rt.1 H.eight hFL hrbp
  have eiv : ivAddr m2 = ivAddr m1 := by
    show reg m2 .rbp + _ = reg m1 .rbp + _
    rw [hrbp]
  have eiv1 : ivAddr m1 = reg m .r12 + 184#64 := by
    show reg m1 .rbp + _ = _
    rw [show reg m1 .rbp = reg m .r12 from E.regs (.rbp, fun m ↦ reg m .r12) (by simp [proveBuildLoc])]
  have ep : (vecBlock m2.dmem (frameAt m2 1968) 24).1 = (vecBlock m1.dmem (frameAt m1 1968) 24).1 := by
    rw [hfr, drop_vec E t Z (by decide) (by decide)]
  have hbs : ∀ q, ¬ InRegions ([] : List (BitVec 64 × Nat)) q := fun _ ⟨_, h, _⟩ ↦ by cases h
  obtain ⟨hlv, hby⟩ := drop_msg E t Z
  have hshared : ∀ q, PoolLate σd pool wp T sc.tbs m2.dmem q → Shared σ' T pool wp cell sc m1.dmem q := fun q hq ↦
    shared_back hD (late_shared hq)
  have hfix : ∀ r ∈ proveImageAll.fixed, ∀ q, InRange r.1 r.2 q → m2.dmem.get? q = m1.dmem.get? q := fun r hr q hq ↦
    (hL.image.same q ⟨r, hr, hq⟩).trans (H.image.same q ⟨r, hr, hq⟩).symm
  refine {
    build := E.build
    rsp := Z.rsp.trans E.rsp
    regs := fun r hr ↦ by
      have h := E.regs r hr
      simp only [proveBuildLoc, List.mem_singleton] at hr
      subst hr
      exact hrbp.trans h
    slots := fun s hs ↦ by
      have h := E.slots s hs
      have hb : ∃ k v, 8 ≤ k ∧ k + 8 ≤ 2888 ∧ s = (frameAt m k, 8, v) := by
        simp only [proveBuildLoc, List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, by decide, by decide, rfl⟩
      obtain ⟨k, v, h1, h2, rfl⟩ := hb
      refine h.of_agree fun i hi8 ↦ ?_
      have hi8 : i < 8 := hi8
      have e : frameAt m k = frameAt m1 k := by
        unfold frameAt
        rw [E.rsp]
      show m2.dmem.get? (frameAt m k + _) = m1.dmem.get? (frameAt m k + _)
      rw [e]
      exact drop_frame E t Z h1 (by omega)
    state := hL
    main := (congrFun Z.threads.1 0).trans E.main
    places := fun hT ↦ PoolPlaces.of_dispatchRt (σ0 := lend σ' bs)
      ⟨(E.places hT).start, (E.places hT).lines, (E.places hT).cells, (E.places hT).words⟩ hT (liveApart_lend hla t.lend.live)
      (poolReady_lend H.ready hla t.lend) hD fun q hq ↦ (hbs q hq).elim
    placed := PoolPlaced.dispatch (σ := lend σ' bs) ⟨E.placed.scratch, E.placed.starts, E.placed.tables,
      E.placed.buffers⟩ hD (fun q hq ↦ ?_) hgs
    file := E.file.of_same hfix
    loader := E.loader.of_same hfix
    image := fun r hr ↦ by
      obtain ⟨h1, h2⟩ := E.image r hr
      exact ⟨fun i hi ↦ (drop_heap t Z (h1 i hi) (h2 _ (inRange_offset hi))).1,
        fun q hq ↦ (drop_heap t Z (BarFix.mapped h1 hq) (h2 q hq)).2⟩
    tables := hgt
    built := by
      have h := E.built
      unfold TablesBuilt at h ⊢
      rw [← h]
      unfold wordOf
      refine congrArg List.sum (List.map_congr_left fun i hi ↦ ?_)
      have := hhead (48 + i) (by have := List.mem_range.mp hi; omega)
      rw [← ProverAsm.Runtime.add_ofNat_add] at this
      exact congrArg (fun o ↦ (o.getD 0).toNat * 256 ^ i) this
    tablesSame := hgs.trans E.tablesSame
    tablesBytes := fun q hq ↦ by
      refine Eq.trans ?_ (E.tablesBytes q hq)
      obtain ⟨r, hr, hx⟩ := hq
      rcases List.mem_cons.mp hr with rfl | hr
      · obtain ⟨i, hi, rfl⟩ := range_offset hx
        exact hhead i hi
      · rw [← E.tablesSame] at hr
        exact (hgb r hr).2 q hx
    tablesApart := by
      obtain ⟨h1, h2, -, h4⟩ := E.tablesApart
      rw [← hgs] at h1 h2 h4
      exact ⟨h1, h2, fun _ _ ↦ List.not_mem_nil, fun q hq hx ↦ h4 q hq ((hscr q).mp hx)⟩
    msg := hmsg
    msgNe := E.msgNe
    msgCap := (wd (by decide) (by decide)).trans E.msgCap
    msgLen := E.msgLen
    msgStack := by
      have h := E.msgStack
      unfold OffStack at h ⊢
      rwa [Z.rsp]
    msgFrame := by rw [Z.rsp]; exact E.msgFrame
    msgOff := fun q hq ↦ by
      have h := H.off q (by rw [E.msg]; exact hq)
      refine ⟨fun hx ↦ h.2.1 (hshared q hx), ?_⟩
      rw [hgs]
      exact (E.msgOff q hq).2
    caps := ⟨(wd (by decide) (by decide)).trans E.caps.1, (wd (by decide) (by decide)).trans E.caps.2⟩
    witness := by
      have ew : proveBuildLoc.witness m = frameAt m1 1824 := by
        show rspOf m + _ = rspOf m1 + _
        rw [E.rsp]
      have hw := drop_witness E t Z
      have hwo := E.witnessOff
      have how := E.owned
      rw [ew] at hw hwo how
      refine E.witness.of_same Z.rsp E.caps.1 E.caps.2 (fun i hi ↦ drop_frame E t Z (by decide) (by omega))
        (fun b hb ↦ (drop_block E t Z (how b (List.mem_append_left _ (List.mem_append_left _ hb))) (hwo b hb).1 (hwo b hb).2).2) hw ?_
      have h := layoutAt_move E.layoutAt hmv hbytes
      rwa [hfr] at h
    witnessOff := fun b hb ↦ by
      rw [drop_witness E t Z] at hb
      exact ⟨List.not_mem_nil, fun q hq hx ↦ (E.witnessOff b hb).2 q hq ((hscr q).mp hx)⟩
    witnessPool := fun b hb q hq ↦ by
      rw [drop_witness E t Z] at hb
      exact ⟨fun hx ↦ (E.witnessPool b hb q hq).1 (ProverAsm.Commit.X64.Ood.pool_back hD hx), (E.witnessPool b hb q hq).2⟩
    layoutFree := fun _ _ ↦ List.not_mem_nil
    layoutPool := fun b hb q hq ↦ ⟨fun hx ↦ (E.layoutPool b hb q hq).1 ((hscr q).mp hx), fun hx ↦ (E.layoutPool b hb q hq).2.1 (ProverAsm.Commit.X64.Ood.pool_back hD hx), (E.layoutPool b hb q hq).2.2⟩
    layoutAt := layoutAt_move E.layoutAt hmv hbytes
    layoutSame := hlsame.trans E.layoutSame
    mu := (wd (by decide) (by decide)).trans E.mu
    lanes := (wd (by decide) (by decide)).trans E.lanes
    sizes := ⟨(wd (by decide) (by decide)).trans E.sizes.logMem,
      fun i hi6 ↦ (wd (by omega) (by omega)).trans (E.sizes.rows i hi6), (wd (by decide) (by decide)).trans
          E.sizes.rate⟩
    owned := fun b hb ↦ by
      rw [drop_witness E t Z, hlsame, hgs] at hb
      have hl := E.owned b hb
      rcases List.mem_append.mp hb with hb | hb
      · rcases List.mem_append.mp hb with hb | hb
        · exact (drop_block E t Z hl (E.witnessOff b hb).1 (E.witnessOff b hb).2).1
        · exact (hlay0 b hb).1
      · exact (hgb b hb).1
    held := fun b hb ↦ by
      obtain ⟨h1, h2, h3, h4⟩ := E.held b hb
      obtain ⟨h5, h6⟩ := drop_block E t Z h3 h2 fun q hq hx ↦
        F.frame_off_live h1 hq (inRange_le (h118 q hx) (show S + 8 ≤ S + 2888 by omega))
      exact ⟨h1, List.not_mem_nil, h5, fun q hq ↦ (h6 q hq).trans (h4 q hq)⟩
    seedSlot := (wd (by decide) (by decide)).trans E.seedSlot
    seedIv := by rw [← eiv1, ← eiv]; exact z2
    seedPi := z3
    lateIn := by
      have hoff := E.lateIn.off
      have hlr : lateReads (vecBlock m1.dmem (frameAt m1 1968) 24).1 a.layout.placements.length p m2 =
          lateReads (vecBlock m1.dmem (frameAt m1 1968) 24).1 a.layout.placements.length p m1 := by
        unfold lateReads
        rw [eiv]
      rw [ep]
      refine ⟨z1, z2, z3, ?_, ?_, fun q hq ↦ ?_⟩
      · rw [eiv]
        exact E.lateIn.noWrap
      · rw [eiv, Z.rsp]
        exact E.lateIn.apart
      · rw [hlr] at hq
        obtain ⟨h1, h2, h3⟩ := hoff q hq
        have hm := lateReads_some E.lateIn q hq
        exact ⟨(Z.byte (q := q) ⟨hm, fun hx ↦ hx.elim h1 h2⟩).1.2, hbs q, fun hx ↦ h3 ((hscr q).mp hx)⟩ }
  obtain ⟨h1, h2, h3⟩ : (m1.dmem.get? q).isSome ∧ ¬ σ'.own q ∧ ¬ InRegions bs q := by
    rcases hq with hq | ⟨b, hb, hx⟩
    · have h := (shared_safe H.ready H.frame hq).1
      exact ⟨h.1, h.2, fun hx ↦ t.lend.shared q hx hq⟩
    · have hl := gPow_live E.tables hb
      refine ⟨live_isSome hla hl hx, ?_, fun ⟨c, hc, hy⟩ ↦ E.tablesApart.freed b hb
        (live_eq hla hl (t.lend.live c hc) hx hy ▸ hc)⟩
      obtain ⟨i, hi, rfl⟩ := range_offset hx
      exact hla.1 b hl i hi
  exact ⟨h1, fun hx ↦ hx.elim h2 h3, hbs q⟩

omit Z in
/-- **From 2656 to 2658**: the facts of 2656 without the trace, whose blocks the runtime took back; the blocks of the
`Witness`, of its layout and of `TABLES` are the same. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.EndAt.toReturn {prog : LeanIsaProgram} {κ : Nat}
    {img : MemoryImage κ} {steps : Array Step} {cold : Option Nat} {rt₀ : Runtime} {T₀ : Nat} {pool₀ wp₀ : BitVec 64}
    {sc0 : Scratches} {k Sd : Nat} (F : WarmStartAt cold rt₀ S σ tb tlsOff prog img steps a T₀ pool₀ wp₀ sc0 m)
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k) (hdrop : DropTraceSpecNoStop rt Sd)
    (hSd : Sd + 8 ≤ S) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 2658) ∧ ∃ σd,
      σd.live = bs.foldl List.erase σ'.live ∧ EndAt rt S σ σd T pool wp tb tlsOff sc a w Q iv pi p hold [] m st.data ∧
      witnessBlocks st.data.dmem (proveBuildLoc.witness m) = witnessBlocks m1.dmem (proveBuildLoc.witness m) ∧
      layoutBlocks a.layout st.data.dmem (frameAt st.data 1896) = layoutBlocks a.layout m1.dmem (frameAt m1 1896) ∧
      gPowBlocks st.data.dmem = gPowBlocks m1.dmem) ⟨m1, Host.addrOf (k + 2656)⟩ := by
  obtain rfl := t.now
  have H := E.state
  refine (drop_quiet_live hp hdrop hSd H.rt H.align H.frame H.df ⟨_, _, _, t.at_⟩ t.regions t.lend.live).mono
    fun st ⟨hpc, σd, Z, hi, hdf, hsav, hlv⟩ ↦ ?_
  have hE := E.drop t Z F hi hdf (hsav .rbp rfl)
  exact ⟨hpc, σd, hlv, hE, drop_witness E t Z, hE.layoutSame.trans E.layoutSame.symm,
    hE.tablesSame.trans E.tablesSame.symm⟩

end

end

#guard_axioms drop_block
#guard_axioms drop_heap
#guard_axioms drop_word
#guard_axioms drop_frame
#guard_axioms drop_state
#guard_axioms EndAt.drop
#guard_axioms EndAt.toReturn

end ProverAsm.Contract.Prove.EntryImage
