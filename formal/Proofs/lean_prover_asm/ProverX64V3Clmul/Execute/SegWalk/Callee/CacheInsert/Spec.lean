module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Stages
public import ProverX64V3Clmul.Execute.SegWalk.Callee.Over.Reach

/-!
# The cache's insert (x86-64): the contract

`insert_for`: under a run whose memory never loses a byte (a claim's) `HashMap<u64, u32>::insert` meets `CacheInsertE`'s
pre and post, given `reserve_rehash`'s
contract (`GrowSpec`), its stops that call's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Hash (blkOf)
open ProverX64V3Clmul.Execute.Links (withVal)
open ProverX64V3Clmul.Execute.SegWalk.Callee.Over (OkAt)
open ProverX64V3Clmul.Execute.ExecuteFoldInsert (code)

public section

variable [Host] {k : Nat} {E : RunCfg} {S : Nat}

/-- **What the contract's precondition gives.** -/
theorem of_pre {σ : RtState} {ctrl : BitVec 64} {t : RawTable UInt64 UInt32} {mp : UInt64 → Option UInt32}
    {m : MachineData} (h : TablePre 16 (bytesE enc64) foldHash64 cachePools (fun _ ↦ True) E.rt (S + 48) σ ctrl t mp m)
    (key : UInt64) : Amb E.rt (S + 48) σ ctrl t.mask m ∧
      (∃ gm, Sta E.rt S σ ctrl t.mask m key mp σ ctrl (withVal t (last8 m.dmem ctrl)) gm m) ∧
      (∀ p ∈ cachePools, PoolOk (S + 48) σ ctrl t.mask m (Kraken.label! p.1).toBitVec p.2) := by
  have hF := ProverX64V3Clmul.Hash.fpre_of_table h
  obtain ⟨hdf, hrt, htab, hrep, hbl, hpl, hdj, hno, hgot, -⟩ := h
  have hr : ∀ r ∈ regions 16 ctrl t.mask, r ∈ regions 16 ctrl t.mask ++ HashTable.poolRegions cachePools := fun r h ↦
    List.mem_append_left _ h
  have A : Amb E.rt (S + 48) σ ctrl t.mask m := by
    refine ⟨hrt, (hF.2.2.1 _ (List.mem_singleton_self _)).1, fun p ⟨r, hr', hp⟩ ↦ hno p ⟨r, ?_, hp⟩, hgot, hbl, ?_⟩
    · obtain rfl := List.mem_singleton.1 hr'
      exact List.mem_cons_self
    · refine ⟨fun r hr' ↦ hdj.1 r ?_, hdj.2.sublist ?_⟩
      · simp only [List.mem_cons, List.cons_append, List.mem_append] at hr' ⊢
        tauto
      · exact ((List.sublist_append_left _ _).cons_cons _).cons_cons _
  refine ⟨A, ⟨_, Mid.refl A, entries_of htab hrep key fun i hi hf ↦ ?_⟩, fun p hp ↦ ?_⟩
  · have h0 : t.mask ≠ 0 := fun h0 ↦ by
      have := (hrep.empty h0).2.2 i (by omega)
      unfold RawTable.Full at hf
      rw [this] at hf
      exact absurd hf (by decide)
    have hbk := hbl (blkOf 16 ctrl t.mask) (by
      rw [ProverX64V3Clmul.Hash.block_ne (by decide) h0]; exact List.mem_singleton_self _)
    have hN := ProverX64V3Clmul.Hash.blkN_of (by decide) hbk.2.2
    intro j hj
    obtain ⟨j', hj', he⟩ := ProverX64V3Clmul.Hash.inRange_off (hN.in_bk hi hj)
    rw [he]
    exact hbk.2.1 j' hj'
  · obtain ⟨hb, hal⟩ := hpl p hp
    have hlen : p.2.length = 16 := by
      simp only [cachePools, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> rfl
    have hm : ((Kraken.label! p.1).toBitVec, 16) ∈ HashTable.poolRegions cachePools :=
      List.mem_map.2 ⟨p, hp, by rw [hlen]⟩
    have hm' : ((Kraken.label! p.1).toBitVec, 16) ∈ regions 16 ctrl t.mask ++ HashTable.poolRegions cachePools :=
      List.mem_append_right _ hm
    have h1 := List.pairwise_cons.1 hdj.2
    have h2 := List.pairwise_cons.1 h1.2
    refine ⟨hlen, hb, hal, hdj.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm')),
      h1.1 _ (List.mem_cons_of_mem _ hm'), h2.1 _ hm', fun r hr' ↦ (List.pairwise_append.1 h2.2).2.2 r hr' _ hm,
      fun i hi ↦ hno _ ⟨_, List.mem_cons_of_mem _ hm, ProverX64V3Clmul.Hints.inRange_off0 hi⟩⟩

variable {σ0 σ : RtState} {ctrl0 ctrl : BitVec 64} {m0 : MachineData} {key : UInt64}
  {mp : UInt64 → Option UInt32} {g : CT} {gm : UInt64 → Option (Vector UInt8 8)}

omit [Host] in
/-- The insert's pool's second word. -/
theorem pool_word {d : DataMem} {b : BitVec 64} (h : BytesAt d b (List.replicate 8 0 ++ List.replicate 8 0xFF)) :
    WordAt d (b + BitVec.ofNat 64 8) 8 18446744073709551615 :=
  wordAt_of_digits (by decide) fun i hi ↦ by
    rw [addr_add, h (8 + i) (by simp; omega)]
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **From the table with room to the return.** -/
theorem body_stage (hE : E.Ok) (hp : Placed code k) {t0 : RawTable UInt64 UInt32} (A : Amb E.rt (S + 48) σ0 ctrl0 t0.mask m0)
    (hT : TableIn E σ0 (S + 48) 16 cachePools ctrl0 t0.mask m0)
    (P : PoolOk (S + 48) σ0 ctrl0 t0.mask m0 (Kraken.label! poolLabel).toBitVec
      (List.replicate 8 0 ++ List.replicate 8 0xFF))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 14)) (hgr : 0 < g.growth) (h0 : g.mask ≠ 0)
    (R : Regs m0 key st.data) (hfr : Frm m0 st.data.dmem)
    (h : Sta E.rt S σ0 ctrl0 t0.mask m0 key mp σ ctrl g gm st.data) :
    Eventually E.tr (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      TablePost 16 (bytesE enc64) foldHash64 0 E.rt (S + 48) σ0 ctrl0 t0
        (fun k ↦ if k = key then some (UInt32.ofBitVec ((reg m0 .rdx).setWidth 32)) else mp k) m0 st'.data ∧
      HoleKept m0 st'.data) st := by
  have hU := A.use hE hT
  have hb := A.base h.mid.kept
  have hrg := h.regs A
  let c : Cx (Vector UInt8 8) := ⟨frm m0, reg m0 .rdi, ctrl, g, key, UnOp.apply .trunc .W32 (reg m0 .rdx), reg m0 .rbp⟩
  have T : Tab E c st.data.dmem := h.tbl.search hb h.blkN hrg hU fun q ⟨r, hr, hq⟩ ↦ by
    rw [regions_ne h0] at hr
    obtain rfl := List.mem_singleton.1 hr
    exact (h.blkAcc hE hT h0 hq).1
  have w0 : WordAt st.data.dmem (reg m0 .rdi + BitVec.ofNat 64 0) 8 ctrl.toNat := by
    rw [show reg m0 .rdi + BitVec.ofNat 64 0 = reg m0 .rdi from BitVec.add_zero _]; exact h.tbl.tab.ptr
  refine (start_stage hE hp T hpc rfl R.rsp R.rdi R.r12 R.r14 R.rbx R.rbp R.df w0 h.tbl.tab.mask).bindR fun st1 L ↦ ?_
  obtain ⟨e, he, j, hj, hje⟩ := ProverX64V3Clmul.Execute.SegWalk.Callee.Over.rep_empty_reach h.tbl.rep c.h
  refine (search hE hp T ⟨j, hj, hje⟩ (by show e ≤ g.mask; omega) (e + 1) 0 st1 (by omega) (Nat.zero_le _) L).bindR
    fun st2 ⟨hA2, h2⟩ ↦ ?_
  rcases h2 with ⟨hpc2, I, hI, hf, hkI, h11⟩ | ⟨hpc2, n, hn, i, hsn, hms, hemp, hsl, hsi⟩
  · -- the key's bucket
    obtain ⟨hwf, hm⟩ := hdr_match T hA2
    refine walk_c hE hp walk_hit hU .nil hwf (by simp [hitE, AllOf, Stop.RetOk]) hpc2 hm ⟨fun S' hok st3 hm3 _ hpc3 ↦ ?_, trivial⟩
    have O := OkAt.of hm3 hok
    have hA3 := hA2.leaf hwf O fun _ h ↦ h
    have h11' : reg st3.data .r11 = - BitVec.ofNat 64 I := by
      rw [O.rv (.r11, .un .neg .W64 (.reg .r11)) (by simp)]
      show UnOp.apply .neg .W64 (reg st2.data .r11) = _
      rw [h11]
      simp only [UnOp.apply, low_W64, ext_W64]
    have h3 : Sta E.rt S σ0 ctrl0 t0.mask m0 key mp σ ctrl g gm st3.data := h.frame A
      (fun p hp ↦ by rw [hA3.mem]; exact hp) fun p _ ↦ by rw [hA3.mem]
    exact exit_stage hE hp A hT h3 (hA3.mem.symm ▸ hfr) hpc3 hA3.rsp hA3.rdi hA3.rax hA3.rbx hA3.rbp hA3.df h11' hI hf hkI
  · -- a new key
    have hno : gm key = none := find_none h.tbl.rep (ProverX64V3Clmul.Hash.hash64_lt _) hsn hms hemp
    have hsf : g.findInsertSlot (ProverX64V3Clmul.Hash.hash64 key) = some (g.fixup i) :=
      slot_found hsl (by have : n ≤ g.mask := hn; omega)
    obtain ⟨hI, hnf, -⟩ := h.tbl.rep.findInsertSlot_spec hsf
    have him : i ≤ g.mask := by
      obtain ⟨n0, -, j', -, -, rfl⟩ := hsl
      exact Nat.and_le_right
    refine (slot_stage hE hp T hpc2 hA2 him hsi rfl hI hnf).bindR fun st3 ⟨hpc3, hA3, hsi3, hr83⟩ ↦ ?_
    have hN := h.blkN h0
    refine (write_stage hE hp h.tbl hb hN (hrg _ (by rw [regions_ne h0]; exact List.mem_singleton_self _))
      ⟨pool_word (P.bytes' A h.mid), P.align, P.coff A h.mid.kept, P.off A h.mid h0⟩ hU
      (fun d q hq ↦ hT.pools d q ⟨_, List.mem_cons_self, hq⟩) (fun d' hk hs q hq ↦ by
        have hM := h.mid.write (m' := { st.data with dmem := d' }) A hk hs fun p hp ↦
          .inr (.inr ⟨_, by rw [ProverX64V3Clmul.Hash.block_ne (by decide) h0]; exact List.mem_singleton_self _, hp⟩)
        exact hM.blkAcc hE hT.thaw ⟨_, by rw [ProverX64V3Clmul.Hash.block_ne (by decide) h0]; exact List.mem_singleton_self _, hq⟩) hsf hgr hpc3 hA3 hsi3 hr83).bindR
      fun st4 ⟨hpc4, hw, hrsp4, hrdi4, hrax4, hrbx4, hrbp4, hdf4, h114⟩ ↦ ?_
    obtain ⟨⟨g', gm', h4, hmk, hf', hk'⟩, hfr4⟩ := h.wrote A h0 hw hno hsf hgr hfr
    exact exit_stage hE hp A hT h4 hfr4 hpc4 hrsp4 hrdi4 hrax4 hrbx4 hrbp4 hdf4 h114 (hmk ▸ hI) hf' hk'

/-- **`HashMap<u64, u32>::insert`** under a claim's run: `CacheInsertE`'s pre and post, for a table of at most `B` entries, its
stops `reserve_rehash`'s. -/
theorem insert_for {Stp : MachineState → Prop} {B : Nat} (hE : E.Ok) (hF : E.Full) (hp : Placed code k) (hrh : GrowSpec E Stp B S)
    (σ : RtState) (ctrl : BitVec 64) (t : RawTable UInt64 UInt32) (mp : UInt64 → Option UInt32) (hB : t.items ≤ B) :
    ∀ m, TablePre 16 (bytesE enc64) foldHash64 cachePools (fun _ ↦ True) E.rt (S + 48) σ ctrl t mp m ∧
      TableIn E σ (S + 48) 16 cachePools ctrl t.mask m → Eventually E.tr (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
        TablePost 16 (bytesE enc64) foldHash64 0 E.rt (S + 48) σ ctrl t
          (fun k ↦ if k = (cacheArgs m).1 then some (cacheArgs m).2 else mp k) m st.data ∧ HoleKept m st.data) ∨ Stp st)
        ⟨m, Kraken.label! cacheInsertLabel⟩ := by
  intro m ⟨h, hT⟩
  obtain ⟨A, ⟨gm, h0⟩, hP⟩ := of_pre h (cacheArgs m).1
  have P1 := hP _ List.mem_cons_self
  have P2 := hP _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
  rw [show Kraken.label! cacheInsertLabel = Host.addrOf k from hp.label (j := 0) (l := cacheInsertLabel) rfl]
  refine (entry_stage hE (A.use hE hT) hp A h0 rfl h.1.df).bindR fun st1 ⟨hpc1, R1, F1, h1⟩ ↦ ?_
  rcases hpc1 with ⟨hpc1, hg⟩ | ⟨hpc1, hg⟩
  · refine (grow_stage (g := withVal t (last8 m.dmem ctrl)) hE hF hp hrh hT A hB h0 (ProverX64V3Clmul.Hash.fpre_of_table h) P2
      hpc1 R1 F1 h1).bindR fun st2 h2 ↦ ?_
    rcases h2 with ⟨σ', ctrl', g', gm', hpc2, hg2, hm2, R2, F2, h2⟩ | h2
    · exact (body_stage hE hp A hT P1 hpc2 hg2 hm2 R2 F2 h2).monoR fun _ h ↦ .inl h
    · exact .done _ (.inr h2)
  · exact (body_stage hE hp A hT P1 hpc1 hg (fun hm ↦ by
      have := (h0.tbl.rep.empty hm).2.1
      omega) R1 F1 h1).monoR fun _ h ↦ .inl h

end

end ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert
