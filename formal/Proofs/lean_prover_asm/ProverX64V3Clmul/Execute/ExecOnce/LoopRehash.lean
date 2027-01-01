module

public import ProverX64V3Clmul.Execute.ExecOnce.LoopNew
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.DispatchRt
import ProverAsm.Runtime.Word
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `execute_once` (x86-64): the names' map grown (612 to 625 or 687)

- `rehash_pre`: `reserve_rehash`'s precondition on `stream_of`, whose header is at frame `808`;
- `rehash_post`: the streams' state after it: the same streams and map, a table with room;
- `c612_step`: for a name not in the map, room made if there is none, to the witness's first entry (625), to 687 without
  one, or to an allocation failure.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (AllocAbort)
open ProverAsm.Statement.TranscriptTier (Region InRegions VecHdr BlocksLive NotOwned stackRegion LiveSwap)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (strFoldHash strEntryIn strPools NoDeleted)

@[expose] public section

/-- The map's header in the frame. -/
abbrev tabHdr (c : Call) : BitVec 64 := c.fr.base + BitVec.ofNat 64 808

/-- What the call may write besides the runtime's memory: the header and the old block. -/
abbrev TabG (c : Call) (h : StrHdr) (a : BitVec 64) : Prop :=
  InRange (tabHdr c) 32 a ∨ InRegions (HashTable.block 24 h.ctrl h.t.mask) a

/-- **The header's four words** at the frame's `808`. -/
structure TabHdrAt (c : Call) (d : DataMem) (ctrl : BitVec 64) (t : HashTable.RawTable String Nat) : Prop where
  ptr : WordAt d (tabHdr c) 8 ctrl.toNat
  mask : WordAt d (c.fr.base + BitVec.ofNat 64 816) 8 t.mask
  growth : WordAt d (c.fr.base + BitVec.ofNat 64 824) 8 t.growth
  items : WordAt d (c.fr.base + BitVec.ofNat 64 832) 8 t.items

/-- **A table with room**, the streams the same. -/
structure Grown [Kraken.Labels] (c : Call) (bl0 : List Region) (M0 : DataMem → Prop) (h h' : StrHdr) (ss : List StrE)
    (ps : List Nat) (tm : String → Option Nat) : Prop where
  s : h'.s = h.s
  p : h'.p = h.p
  str : StrA c bl0 M0 h' ss ps tm
  room : 0 < h'.t.growth

end

public section

section
variable [Kraken.Labels] {c : Call} {bl0 : List Region} {M0 : DataMem → Prop} {h : StrHdr} {ss : List StrE}
  {ps : List Nat} {tm : String → Option Nat} {σ' : RtState} {d1 d2 : MachineData}

/-- **What the table reads besides its header** is one region off the frame, the callee's stack and the pool. -/
theorem tab_region (he : Entry c) (hS : StrA c bl0 M0 h ss ps tm) (hR : RhOk c M0)
    (hrt : c.fr.RtNow σ' (h.blocks ++ bl0) d1) : ∃ r : Region, HashTable.regions 24 h.ctrl h.t.mask = [r] ∧
      NoWrap r.1 r.2 ∧ Apart c.fr.base (frameSize + 8) r.1 r.2 ∧
      Apart (c.fr.base - BitVec.ofNat 64 c.S) (c.S + 8) r.1 r.2 ∧ Apart r.1 r.2 (addrOf ".LCPI273_0") 16 := by
  have hbs : c.fr.base - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize) := he.ok.base_sub
  by_cases h0 : h.t.mask = 0
  · obtain ⟨har, hap⟩ := hS.ok.stat h0
    refine ⟨(h.ctrl, 16), by rw [HashTable.regions, ite_eq_left h0], har.2.1, he.ok.area_frame har, ?_, hap⟩
    have := har.2.2.1
    rw [hbs]
    unfold Apart at this ⊢
    dsimp only at this ⊢
    omega
  · have hb := tab_block (ctrl := h.ctrl) h0
    generalize hr : (h.ctrl - BitVec.ofNat 64 (HashTable.ctrlOff 24 (h.t.mask + 1)),
      HashTable.ctrlOff 24 (h.t.mask + 1) + h.t.mask + 1 + 16) = r at hb
    have hm := mem_t (bl0 := bl0) hb
    have hpos := rtNow_pos hrt hm
    refine ⟨r, ?_, (hrt.handed r hm).2.1, ?_, ?_, ?_⟩
    · rw [HashTable.regions, ite_eq_right h0, HashTable.block, ite_eq_right h0, hr]
    · exact Or.symm (Fr.apart_of_heapish hpos (by decide) (hrt.heapish hm) he.ok.frame_clean)
    · refine ProverAsm.Runtime.apart_of_bytes (by omega) hpos fun i hi hin ↦
        he.ok.not_scratchRet_of_heapish (hrt.heapish hm i hi) ?_
      rw [hbs] at hin
      unfold scratchRet
      unfold InRange at hin ⊢
      dsimp only at hin ⊢
      omega
    · exact Fr.apart_of_heapish hpos (by decide) (hrt.heapish hm) (he.ok.clean_of_area hR.area)

/-- **The map has fewer than `2 ^ 32` entries**: each full bucket names a stream of its own. -/
theorem items_lt (hO : StrOk c h ss ps tm) : h.t.items < 2 ^ 32 := by
  rw [hO.rep.items]
  refine Nat.lt_of_le_of_lt ?_ hO.lt32
  unfold HashTable.RawTable.count
  have hm : ∀ i ∈ (List.range (h.t.mask + 1)).filter fun i ↦ decide (h.t.Full i),
      ∃ hi : h.t.val i < ss.length, ss[h.t.val i].1 = h.t.key i := fun i hi ↦ by
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi
    exact (hO.map _ _).mp (hO.rep.full i (by omega) hi.2)
  have hnd : (((List.range (h.t.mask + 1)).filter fun i ↦ decide (h.t.Full i)).map h.t.val).Nodup := by
    refine List.Nodup.map_on (fun i hi j hj he ↦ ?_) (List.nodup_range.filter _)
    obtain ⟨_, h1⟩ := hm i hi
    obtain ⟨_, h2⟩ := hm j hj
    rw [List.mem_filter, List.mem_range, decide_eq_true_eq] at hi hj
    refine hO.rep.uniq i (by omega) j (by omega) hi.2 hj.2 ?_
    rw [← h1, ← h2]
    simp only [he]
  have hle := (hnd.subperm (l₂ := List.range ss.length) fun w hw ↦ by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact List.mem_range.mpr (hm i hi).1).length_le
  rwa [List.length_map, List.length_range] at hle

/-- **`reserve_rehash`'s precondition** on `stream_of` without room. -/
theorem rehash_pre (he : Entry c) (hS : StrA c bl0 M0 h ss ps tm) (hR : RhOk c M0)
    (hrt : c.fr.RtNow σ' (h.blocks ++ bl0) d1) (hd : rspOf d1 = c.fr.base) (hk : c.fr.Keeps d1)
    (hdf : d1.df = false) (hdi : reg d1 .rdi = tabHdr c) (hw : TabHdrAt c d1.dmem h.ctrl h.t)
    (hM : StrM c M0 h ss ps d1.dmem) (h0 : h.t.growth = 0) :
    HashTable.TablePre 24 (strEntryIn (NameByte c)) strFoldHash strPools
      (fun m ↦ strRehashExtra (NameByte c) σ' c.S h.ctrl h.t.mask m ∧ h.t.growth = 0 ∧ NoDeleted h.t ∧
        h.t.items < 2 ^ 32 ∧ HoleUnmapped m.dmem) c.rt c.S σ'
      h.ctrl h.t tm d1 := by
  obtain ⟨r1, r2, r3, r4⟩ := he.ok.rsp_toNat
  have hF : frameSize = c.fr.F := rfl
  have hfn : c.fr.base.toNat + (frameSize + 8) ≤ 2 ^ 64 := he.ok.frame_clean.1
  have hF2 : 840 ≤ frameSize := by decide
  have hH : (tabHdr c).toNat = c.fr.base.toNat + 808 := toNat_add_ofNat _ _ (by omega)
  have hbs : (c.fr.base - BitVec.ofNat 64 c.S).toNat = c.fr.base.toNat - c.S := by
    rw [show c.fr.base - BitVec.ofNat 64 c.S = rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize) from he.ok.base_sub]
    have r3' : (rspOf c.m0 - BitVec.ofNat 64 (c.S + frameSize)).toNat = (rspOf c.m0).toNat - (c.S + frameSize) := r3
    have r4' : c.fr.base.toNat = (rspOf c.m0).toNat - frameSize := r4
    omega
  have hSb : c.S ≤ c.fr.base.toNat := by
    have r1' : c.S + frameSize ≤ (rspOf c.m0).toNat := r1
    have r4' : c.fr.base.toNat = (rspOf c.m0).toNat - frameSize := r4
    omega
  -- the header's bytes
  have inH : ∀ {a}, InRange (tabHdr c) 32 a → ∃ j < frameSize + 8, a = c.fr.base + BitVec.ofNat 64 j := fun h ↦ by
    obtain ⟨j, hj, e, -⟩ := hdr_frame (c := c) (o := 808) (n := 32) (by omega) h
    exact ⟨j, hj, e⟩
  obtain ⟨r, hr, hr1, hr2, hr3, hr4⟩ := tab_region he hS hR hrt
  have pfr := he.ok.area_frame hR.area
  have pst := hR.area.2.2.1
  rw [show rspOf c.fr.m0 - BitVec.ofNat 64 (c.fr.S + c.fr.F) = c.fr.base - BitVec.ofNat 64 c.S from
    he.ok.base_sub.symm] at pst
  refine ⟨(by call_rule hdf), he.ok.rtPre_call hrt hd hk, ⟨?_, ?_, ?_, ?_, hS.ok.al, hM.2.tab.bytes, fun i hi hf ↦ ?_⟩, hS.ok.rep,
    fun b hb ↦ ?_, fun q hq ↦ ?_, ?_, fun a ha ↦ ?_, fun l hl i hi hin ↦ ?_, fun a ha ↦ ?_, h0, hS.ok.noDel, items_lt hS.ok,
    hR.hole.of_kept hrt.hole⟩
  · rw [hdi]; exact hw.ptr
  · rw [hdi, BitVec.add_assoc]; exact hw.mask
  · rw [hdi, BitVec.add_assoc]; exact hw.growth
  · rw [hdi, BitVec.add_assoc]; exact hw.items
  · obtain ⟨⟨w0, w8, wb⟩, w16⟩ := hM.2.tab.ent i hi hf
    obtain ⟨hnw, -, har, hpr⟩ := hS.ok.key i hi hf
    exact ⟨⟨⟨h.kq i, w0, w8, wb, hnw⟩, w16⟩, h.kq i, w0, fun j hj ↦
      ⟨⟨_, _, har (by omega), ProverX64V3Clmul.Hints.inRange_off0 hj⟩, hpr j hj⟩⟩
  · have hm := mem_t (bl0 := bl0) hb
    exact ⟨(hrt.live b).mpr (.inl hm), (hrt.handed b hm).1, (hrt.handed b hm).2.1⟩
  · rw [strPools, List.mem_singleton] at hq
    subst hq
    exact ⟨hR.bytes _ hM.1, hR.al⟩
  · rw [hdi, hr]
    unfold stackRegion
    rw [hd]
    simp only [HashTable.poolRegions, strPools, List.map_cons, List.map_nil, List.length_replicate, List.cons_append,
      List.nil_append]
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · show (tabHdr c).toNat + 32 ≤ 2 ^ 64
        omega
      · show (c.fr.base - BitVec.ofNat 64 c.S).toNat + (c.S + 8) ≤ 2 ^ 64
        omega
      · exact hr1
      · exact hR.area.2.1
    · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
        false_imp_iff, implies_true, List.Pairwise.nil, and_true]
      replace pfr : Apart c.fr.base (frameSize + 8) (Kraken.label! ".LCPI273_0").toBitVec 16 := pfr
      replace pst : Apart (c.fr.base - BitVec.ofNat 64 c.S) (c.S + frameSize + 8) (Kraken.label! ".LCPI273_0").toBitVec
        16 := pst
      refine ⟨⟨?_, ?_, ?_⟩, ⟨hr3, ?_⟩, hr4⟩
      · unfold Apart; omega
      · unfold Apart at hr2 ⊢; omega
      · unfold Apart at pfr ⊢; omega
      · unfold Apart at pst ⊢; omega
  · obtain ⟨x, hx, hin⟩ := ha
    simp only [HashTable.poolRegions, strPools, List.map_cons, List.map_nil, List.length_replicate, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [hdi] at hin
      obtain ⟨j, hj, rfl⟩ := inH hin
      exact Fr.not_own_clean hrt.own he.ok.frame_clean hj
    · obtain ⟨j, hj, rfl⟩ := SegRun.inRange_addr hin
      exact Fr.not_own_clean hrt.own (he.ok.clean_of_area hR.area) hj
  · rw [hdi] at hin
    obtain ⟨j, hj, e⟩ := inH hin
    exact (he.ok.safe_frame hrt.own hj).2 ⟨l, hl, i, hi, e.symm⟩
  · obtain ⟨-, a2, a3, a4, -⟩ := ha.1.off he.ok
    refine ⟨fun h ↦ a3 (hrt.own a h), fun h ↦ a2 (he.ok.scratch_sub hd h), fun h ↦ ?_, fun ⟨x, hx, hin⟩ ↦ ?_⟩
    · rw [hdi] at h
      obtain ⟨j, hj, rfl⟩ := inH h
      exact a4 (ProverX64V3Clmul.Hints.inRange_off0 hj)
    · obtain ⟨j, hj, rfl⟩ := SegRun.inRange_addr hin
      exact a3 (hrt.heapish (mem_t hx) j hj)

/-- **A name whose bytes lie in areas of the entry** is in one. -/
theorem nameOk_of (he : Entry c) {q : BitVec 64} {s : String} (hnw : NoWrap q s.utf8ByteSize)
    (hlt : s.utf8ByteSize < 2 ^ 63) (hR : ∀ i < s.utf8ByteSize, NameByte c (q + BitVec.ofNat 64 i)) : NameOk c q s := by
  refine ⟨hnw, hlt, fun h0 ↦ ⟨fun i hi ↦ ((hR i hi).1.off he.ok).2.2.2.2, hnw,
    ProverAsm.Runtime.apart_of_bytes (by omega) h0 fun i hi h ↦ ((hR i hi).1.off he.ok).2.1 h,
    fun i hi ↦ ((hR i hi).1.off he.ok).1⟩, fun i hi ↦ (hR i hi).2⟩

/-- **The keys of a table a callee built**: each full bucket's `&str`, its bytes an area of the entry. -/
theorem tab_keys (he : Entry c) (hS : StrA c bl0 M0 h ss ps tm) (hM : StrsAt c d1.dmem h.s.ptr ss) {a ctrl' : BitVec 64}
    {t' : HashTable.RawTable String Nat} (hrep : t'.Rep strFoldHash tm)
    (hat : HashTable.RawTableAtBy 24 (strEntryIn (NameByte c)) d2.dmem a ctrl' t') :
    ∃ kq : Nat → BitVec 64, ∀ i ≤ t'.mask, t'.Full i →
      StrRefP d2.dmem (HashTable.bucketAt ctrl' 24 i) (kq i) (t'.key i) ∧ NameOk c (kq i) (t'.key i) := by
  have hkey : ∀ i ≤ t'.mask, t'.Full i → ∃ q, StrRefP d2.dmem (HashTable.bucketAt ctrl' 24 i) q (t'.key i) ∧
      NameOk c q (t'.key i) := fun i hi hf ↦ by
    obtain ⟨⟨⟨q, w0, w8, wb, hnw⟩, -⟩, q', w0', hin⟩ := hat.elems i hi hf
    obtain rfl : q = q' := BitVec.eq_of_toNat_eq (w0.2.symm.trans w0'.2)
    obtain ⟨hw, e⟩ := (hS.ok.map _ _).mp (hrep.full i hi hf)
    obtain ⟨⟨_, -, hok⟩, -⟩ := hM _ hw
    rw [e] at hok
    exact ⟨q, ⟨w0, w8, wb⟩, nameOk_of he hnw hok.2.1 hin⟩
  classical
  refine ⟨fun i ↦ if H : i ≤ t'.mask ∧ t'.Full i then (hkey i H.1 H.2).choose else 0, fun i hi hf ↦ ?_⟩
  dsimp only
  rw [dite_eq_left ⟨hi, hf⟩]
  exact (hkey i hi hf).choose_spec

/-- **The streams' state on another table** with the same map and room. -/
theorem StrA.retab (hS : StrA c bl0 M0 h ss ps tm) {ctrl' : BitVec 64} {t' : HashTable.RawTable String Nat}
    {kq : Nat → BitVec 64} (hrep : t'.Rep strFoldHash tm) (hnd : NoDeleted t') (hal : ctrl'.toNat % 16 = 0)
    (hroom : 0 < t'.growth) (hkey : ∀ i ≤ t'.mask, t'.Full i → NameOk c (kq i) (t'.key i))
    (hnb : (HashTable.block 24 ctrl' t'.mask ++ (h.s.block 40 ++ (h.p.block 8 ++ bl0))).Nodup) :
    Grown c bl0 M0 h ⟨h.s, h.p, ctrl', t', kq⟩ ss ps tm where
  s := rfl
  p := rfl
  room := hroom
  str :=
    { ok :=
        { len := hS.ok.len
          sLe := hS.ok.sLe
          pLe := hS.ok.pLe
          sLt := hS.ok.sLt
          pLt := hS.ok.pLt
          lt32 := hS.ok.lt32
          rep := hrep
          noDel := hnd
          map := hS.ok.map
          al := hal
          stat := fun h0 ↦ absurd (hrep.empty h0).2.1 (Nat.ne_of_gt hroom)
          key := hkey }
      nd := (perm_t (h := ⟨h.s, h.p, ctrl', t', kq⟩) (bl0 := bl0)).nodup_iff.mpr hnb
      held := hS.held }

/-- The room left is a word. -/
theorem growth_lt (hS : StrA c bl0 M0 h ss ps tm) (hrt : c.fr.RtNow σ' (h.blocks ++ bl0) d1) :
    h.t.growth < 2 ^ 64 := by
  have h1 := hS.ok.rep.growth
  have h2 := HashTable.RawTable.capOf_lt h.t.mask
  by_cases h0 : h.t.mask = 0
  · have := (hS.ok.rep.empty h0).2.1
    omega
  · have hnw := (hrt.handed _ (mem_t (bl0 := bl0) (tab_block (ctrl := h.ctrl) h0))).2.1
    unfold NoWrap at hnw
    dsimp only at hnw
    omega

end

section
variable [Host] {c : Call} {bl0 : List Region} {M0 : DataMem → Prop} {h : StrHdr} {ss : List StrE}
  {ps : List Nat} {tm : String → Option Nat} {σ' : RtState} {d1 d2 : MachineData}

/-- **The runtime and the function's other blocks after `reserve_rehash`.** -/
theorem rehash_rt (he : Entry c) (hS : StrA c bl0 M0 h ss ps tm) (hrt : c.fr.RtNow σ' (h.blocks ++ bl0) d1)
    (hd : rspOf d1 = c.fr.base) (hk : c.fr.Keeps d1) {σ'' : RtState} {ctrl' : BitVec 64} {m : Nat}
    (hpost : RtPostRel c.rt c.S σ' σ'' (TabG c h) (InRegions (HashTable.block 24 h.ctrl h.t.mask)) d1 d2)
    (hown : ∀ a, σ''.own a → σ'.own a ∨ (d1.dmem.get? a).isNone ∨ InRegions (HashTable.block 24 h.ctrl h.t.mask) a)
    (hlive : σ''.live.Perm
      (HashTable.block 24 ctrl' m ++ (HashTable.block 24 h.ctrl h.t.mask).foldl List.erase σ'.live))
    (hmov : ProverAsm.Statement.TranscriptTier.Moved c.S σ' σ'' d1 d2 (HashTable.block 24 h.ctrl h.t.mask)
      (HashTable.block 24 ctrl' m)) (hh : HoleKept d1 d2) :
    c.fr.RtNow σ'' (HashTable.block 24 ctrl' m ++ (h.s.block 40 ++ (h.p.block 8 ++ bl0))) d2 ∧
      (HashTable.block 24 ctrl' m ++ (h.s.block 40 ++ (h.p.block 8 ++ bl0))).Nodup ∧
      ∀ a, Held c (h.s.block 40 ++ (h.p.block 8 ++ bl0)) a → d2.dmem.get? a = d1.dmem.get? a := by
  have hrt1 := rtNow_mem hrt fun b ↦ (perm_t (h := h) (bl0 := bl0)).symm.mem_iff
  have hnd1 := (perm_t (h := h) (bl0 := bl0)).nodup_iff.mp hS.nd
  have hnot : ∀ b ∈ h.s.block 40 ++ (h.p.block 8 ++ bl0), b ∉ HashTable.block 24 h.ctrl h.t.mask := fun b hb hb' ↦
    (List.nodup_append.mp hnd1).2.2 b hb' b hb rfl
  have hone := tab_one h.ctrl h.t.mask
  have hsw := swap_live hone hrt1.at'.2.1.2.1 (fun b hb ↦ rtNow_pos hrt1 (List.mem_append_left _ hb)) hlive
  exact ⟨rtNow_swap he.ok hrt1 hk hpost hown hsw hmov hnot hh,
    swap_nodup hone (tab_one ctrl' m) hpost.2.2.1.2.1 hlive (fun b hb ↦ rtNow_pos hrt1 (List.mem_append_right _ hb))
      (fun b hb ↦ (hrt1.live b).mpr (.inl (List.mem_append_right _ hb))) hnd1,
    fun a ha ↦ held_swap (o := 808) (n := 32) he hrt1 hnot hd hk (by decide) hpost ha⟩

/-- **The streams' state after `reserve_rehash`**: a table with room, the rest as it was. -/
theorem rehash_post (he : Entry c) (hS : StrA c bl0 M0 h ss ps tm) (hrt : c.fr.RtNow σ' (h.blocks ++ bl0) d1)
    (hd : rspOf d1 = c.fr.base) (hk : c.fr.Keeps d1) (hdi : reg d1 .rdi = tabHdr c)
    (hM : StrM c M0 h ss ps d1.dmem)
    (hq : StrRehashPost (NameByte c) c.rt c.S σ' h.ctrl h.t tm d1 d2) :
    d2.df = false ∧ (∃ σ'', RtPostRel c.rt c.S σ' σ'' (TabG c h)
        (InRegions (HashTable.block 24 h.ctrl h.t.mask)) d1 d2) ∧
      ∃ h', Grown c bl0 M0 h h' ss ps tm ∧ (∃ σ'', c.fr.RtNow σ'' (h'.blocks ++ bl0) d2) ∧ StrM c M0 h' ss ps d2.dmem ∧
        TabHdrAt c d2.dmem h'.ctrl h'.t := by
  obtain ⟨hdf2, hh, σ'', ctrl', t', hpost, hown, hat, hrep, hadd, hnd', hlive, hmov⟩ := hq
  rw [hdi] at hpost hat
  obtain ⟨hrt2, hnb, hsame⟩ := rehash_rt he hS hrt hd hk hpost hown hlive hmov hh
  obtain ⟨kq, hkq⟩ := tab_keys he hS hM.2.str hrep hat
  have hG := hS.retab (kq := kq) hrep hnd' hat.align hadd (fun i hi hf ↦ (hkq i hi hf).2) hnb
  have w16 := hat.mask
  have w24 := hat.growth
  have w32 := hat.items
  rw [BitVec.add_assoc] at w16 w24 w32
  have hT : TabAt d2.dmem ctrl' t' kq := ⟨hat.ctrlBytes, fun i hi hf ↦ ⟨(hkq i hi hf).1, (hat.elems i hi hf).1.2⟩⟩
  have hM0 := hS.held _ _ (fun a ha ↦ hsame a (ha.mono fun _ hX ↦
    List.mem_append_right _ (List.mem_append_right _ hX))) hM.1
  have hs := (strs_held (c := c) hS.ok.sLe).mono (fun _ hX ↦ List.mem_append_left _ hX) _ _ hsame hM.2.str
  have hp := (pops_held (c := c) (hS.ok.len ▸ hS.ok.pLe)).mono
    (fun _ hX ↦ List.mem_append_right _ (List.mem_append_left _ hX)) _ _ hsame hM.2.pop
  exact ⟨hdf2, ⟨σ'', hpost⟩, ⟨h.s, h.p, ctrl', t', kq⟩, hG,
    ⟨σ'', rtNow_mem hrt2 fun b ↦ (perm_t (h := ⟨h.s, h.p, ctrl', t', kq⟩) (bl0 := bl0)).mem_iff⟩,
    ⟨hM0, hs, hp, hT⟩, hat.ptr, w16, w24, w32⟩

end

variable [Host] {k : Nat} {c : Call} {D : BitVec 64 → Prop} {bl0 : List Region} {M0 : DataMem → Prop}
  {g0 g1 g : Nat → BitVec 64} {st : MachineState} {e p : BitVec 64} {s : String} {v : Nat} {h : StrHdr}
  {ss : List StrE} {ps : List Nat} {tm : String → Option Nat}

/-- **612's step**: room for one more entry, made if there is none, and into the search in the witness. -/
theorem c612_step (hp : Placed code k) (he : Entry c) (hl : EoLabs c) (hrh : StrRehashSpec c.rt c.S)
    (hS : StrA c bl0 M0 h ss ps tm) (hR : RhOk c M0) (hA : AtNew k c D c612 g0 g1 bl0 M0 e p s v h ss ps g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ h', Grown c bl0 M0 h h' ss ps tm ∧
      AtSrch k c D g0 g1 bl0 M0 e p s v h' ss ps st') ∨ AllocAbort st') st := by
  have hP := hA.at'.p
  have hrs : c612.rs = baseRs ++ [(52, 32), (156, 16)] := rfl
  obtain ⟨hk0, hk1, hk2⟩ := ok_c612
  obtain ⟨hrsp, hrdi, -⟩ := call_c612_0
  obtain ⟨σ', hrt⟩ := hP.rt
  have hglt := growth_lt hS hrt
  have hrcx : (c612.envAt k g st.data).vars Reg64.rcx.idx = reg c.m0 .rcx := hA.at'.fixed.regs .rcx
  have hn := wit_zero hrcx he
  have hz : (SBool.cmp .eq .W64 (.var 64) (.lit 0)).eval (c612.envAt k g st.data) = decide (h.t.growth = 0) := by
    show (low .W64 (g 64) == low .W64 (BitVec.ofNat 64 0)) = _
    rw [low_W64, low_W64, hA.str.g64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hglt]
  have same : ∀ {st' : MachineState}, h.t.growth ≠ 0 → AtSrch k c D g0 g1 bl0 M0 e p s v h ss ps st' →
      ∃ h', Grown c bl0 M0 h h' ss ps tm ∧ AtSrch k c D g0 g1 bl0 M0 e p s v h' ss ps st' := fun h0 hs ↦
    ⟨h, ⟨rfl, rfl, hS, Nat.pos_of_ne_zero h0⟩, hs⟩
  refine At2.walk hp hA.at' wk612 ⟨rfl, trivial, trivial, trivial⟩
    ⟨fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- no room: `reserve_rehash`
    have h0 : h.t.growth = 0 := of_decide_eq_true (hz.symm.trans hc.1)
    have hW := callOk2_within hk0
    have hkm : c.fr.Keeps st1.data := hA.at'.kept.trans (hm.kept_ro hA.at'.wf)
    have hr0 := region0 hrs hA.at'
    have hrsp1 : rspOf st1.data = c.fr.base := by
      rw [show rspOf st1.data = _ from hm.regs .rsp _ hrsp]
      show (c612.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hr0, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
    have hL := hP.leaf (g' := g) he hrs hA.at' hS.heldM hm hW fun _ _ ↦ rfl
    have hrt1 : c.fr.RtNow σ' (h.blocks ++ bl0) st1.data := rtNow_leaf hA.at' hrt hm hW (frame_writes he hrs hA.at' hrt)
    have hdi : reg st1.data .rdi = tabHdr c := (hm.regs .rdi _ hrdi).trans (eval_ptr hr0 808)
    have fword : ∀ {o j : Nat} {x : Nat}, 8 ≤ o → o + 8 ≤ frameSize → (⟨0, o, 8, .var j⟩ : Write) ∈ c612.words →
        (g j).toNat = x → WordAt st1.data.dmem (c.fr.base + BitVec.ofNat 64 o) 8 x := fun ho ho' hw e ↦ by
      have := frame_known he hrs hA.at' hm grow_writes.1 (t := 8)
        (fun a h ↦ .inl (lim8 hrs hA.at' a h (by decide))) ho ho' hw
      rwa [show ((Sym.var _).eval (c612.envAt k g st.data)).toNat = _ from e] at this
    have small : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun hx ↦ by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx]
    have hcap := HashTable.RawTable.capOf_lt h.t.mask
    have hgr := hS.ok.rep.growth
    have hmk : h.t.mask < 2 ^ 63 := by
      by_cases hm0 : h.t.mask = 0
      · omega
      · have hnw := (hrt.handed _ (mem_t (bl0 := bl0) (tab_block (ctrl := h.ctrl) hm0))).2.1
        unfold NoWrap HashTable.ctrlOff at hnw
        dsimp only at hnw
        omega
    have hw : TabHdrAt c st1.data.dmem h.ctrl h.t :=
      ⟨fword (by decide) (by decide) (by decide +kernel) (congrArg _ hA.str.g62),
        fword (by decide) (by decide) (by decide +kernel) ((congrArg _ hA.str.g63).trans (small (by omega))),
        fword (by decide) (by decide) (by decide +kernel) ((congrArg _ hA.str.g64).trans (small hglt)),
        fword (by decide) (by decide) (by decide +kernel) ((congrArg _ hA.str.g65).trans (small (by omega)))⟩
    have hpre := rehash_pre he hS hR hrt1 hrsp1 hkm hL.df hdi hw hL.mem h0
    refine (hdr_call (o := 808) (n := 32) he hl (A := c612) (B := c781) (mA := []) rfl rfl rfl rfl rfl rfl rfl rfl
      (σ := []) (resM := tabRes) (by decide) (by decide) (by decide) hk0
      (P' := fun g' d ↦ ∃ h', Grown c bl0 M0 h h' ss ps tm ∧ NewG g1 e p s v g' ∧ StrG h' ss.length g' ∧
        PAft c g0 (h'.blocks ++ bl0) (StrM c M0 h' ss ps) g' d)
      hA.at' (fun a h ↦ .inl h) hm hpc hrsp1 (old := HashTable.block 24 h.ctrl h.t.mask) (fun _ hb ↦ mem_t hb) hrt1
      (fun r b sz h12 hr ↦ ?_) (Stp := AllocAbort)
      (Qc := StrRehashPost (NameByte c) c.rt c.S σ' h.ctrl h.t tm)
      (hrh (NameByte c) σ' h.ctrl h.t tm) hpre fun d2 hq ↦ ?_).bind
      fun st2 hr2 ↦ ?_
    · have hr' : (c612.regions g)[r]? = some (b, sz) := hr
      rw [Cut.regions_get, List.getElem?_eq_none (show c612.rs.length ≤ r from h12)] at hr'
      cases hr'
    · obtain ⟨hdf2, hpost, h', hG, hrt2, hM2, hw2⟩ := rehash_post he hS hrt1 hrsp1 hkm hdi hL.mem hq
      refine ⟨hpost, h', hG, ?_⟩
      have hgk : ∀ j, j < 62 ∨ 65 < j → gC [] [] tabRes (c612.envAt k g st.data) d2 j = g j := fun j hj ↦
        gC_gok [] [] tabRes (c612.envAt k g st.data) d2 j (by
          simp only [exOf, tabRes, List.map_nil, List.map_cons, List.nil_append, List.contains_eq_mem,
            decide_eq_false_iff_not, List.mem_cons, List.not_mem_nil, or_false]
          omega)
      have hb0 : (c612.envAt k g st.data).base 0 = c.fr.base := Env.base_eq hr0
      have hgw : ∀ {j o x : Nat}, gC [] [] tabRes (c612.envAt k g st.data) d2 j =
          word d2.dmem ((c612.envAt k g st.data).base 0 + BitVec.ofNat 64 o) →
          WordAt d2.dmem (c.fr.base + BitVec.ofNat 64 o) 8 x →
          gC [] [] tabRes (c612.envAt k g st.data) d2 j = BitVec.ofNat 64 x := fun e hw ↦ by
        rw [e, hb0]
        exact ProverAsm.Runtime.word_of_wordAt hw
      refine ⟨hA.new.of fun i _ hi ↦ hgk i (by omega), ?_,
        { df := hdf2
          ghosts := fun j hj ↦ (hgk j (.inl (by omega))).trans (hP.ghosts j hj)
          rt := hrt2
          mem := hM2 }⟩
      exact
        { g56 := (hgk 56 (by decide)).trans (hA.str.g56.trans (by rw [hG.s]))
          g57 := (hgk 57 (by decide)).trans (hA.str.g57.trans (by rw [hG.s]))
          g58 := (hgk 58 (by decide)).trans hA.str.g58
          g59 := (hgk 59 (by decide)).trans (hA.str.g59.trans (by rw [hG.p]))
          g60 := (hgk 60 (by decide)).trans (hA.str.g60.trans (by rw [hG.p]))
          g61 := (hgk 61 (by decide)).trans hA.str.g61
          g62 := (hgw (o := 808) rfl hw2.ptr).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
          g63 := hgw (o := 816) rfl hw2.mask
          g64 := hgw (o := 824) rfl hw2.growth
          g65 := hgw (o := 832) rfl hw2.items }
    · rcases hr2 with ⟨g2, hA2⟩ | h
      · obtain ⟨h', hG, hN2, hStr2, hP2⟩ := hA2.p
        have hA3 : AtNew k c D c781 g0 g1 bl0 M0 e p s v h' ss ps g2 st2 := ⟨hN2, hStr2, { hA2 with p := hP2 }⟩
        obtain ⟨j0, j1⟩ := ok_c781
        have hrcx2 : (c781.envAt k g2 st2.data).vars Reg64.rcx.idx = reg c.m0 .rcx := hA2.fixed.regs .rcx
        have hn2 := wit_zero hrcx2 he
        exact At2.walk hp hA2 wk781 ⟨trivial, trivial, trivial⟩
          ⟨fun st3 ⟨hm3, hc3, hpc3⟩ ↦ .done _ (.inl ⟨h', hG, srch_start he hG.str (A := c781) rfl rfl rfl hA3 hm3
              (.inl ⟨of_decide_eq_true (hn2.symm.trans hc3.1), j0, hpc3⟩)⟩),
            fun st3 ⟨hm3, hc3, hpc3⟩ ↦ .done _ (.inl ⟨h', hG, srch_start he hG.str (A := c781) rfl rfl rfl hA3 hm3
              (.inr ⟨of_decide_eq_false (hn2.symm.trans hc3.1), j1, hpc3⟩)⟩), trivial⟩
      · exact .done _ (.inr h)
  · -- room, no entry
    have h0 : h.t.growth ≠ 0 := of_decide_eq_false (hz.symm.trans hc.2.1)
    exact .done _ (.inl (same h0 (srch_start he hS (A := c612) rfl rfl rfl hA hm
      (.inl ⟨of_decide_eq_true (hn.symm.trans hc.1), hk1, hpc⟩))))
  · -- room, a first entry
    have h0 : h.t.growth ≠ 0 := of_decide_eq_false (hz.symm.trans hc.2.1)
    exact .done _ (.inl (same h0 (srch_start he hS (A := c612) rfl rfl rfl hA hm
      (.inr ⟨of_decide_eq_false (hn.symm.trans hc.1), hk2, hpc⟩))))

#guard_axioms c612_step

end

end ProverX64V3Clmul.Execute.ExecOnce
